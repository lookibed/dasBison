options gen2
options indenting = 4
options strict_smart_pointers = true

module lalr shared public

require daslib/strings_boost

// An LALR(1) table builder over integer terminals: terminal ids 0..n-1 a program declares, rules
// by name, productions as sequences of terminal ids and rules. The end of input is the terminal id
// after the last declared one. A cell more than one action claims keeps every action (`alt`);
// nothing is resolved here. `lr_parse` runs the tables deterministically over a token array.

//! One production: `rhs` holds terminal ids (`>= 0`) and rules (`-(1 + rule)`, see `rule_sym`).
struct Production {
    lhs : int
    rhs : array<int>
}

//! Assembles a grammar: terminals and rules by name or count, productions over them.
struct LalrBuilder {
    term_names : array<string>
    term_index : table<string; int>
    rule_names : array<string>
    rule_index : table<string; int>
    prods : array<Production>
    prec_terms : array<int2>    //!< per terminal: (level, associativity), written by `bison/prec`
    prec_prods : array<int>     //!< per production: the terminal whose precedence it takes, or -1
}

//! Bison's `%define lr.default-reduction`: which states reduce by default, on every lookahead with
//! no action of its own. `most` is bison's default for LALR.
enum DefaultReduction {
    most        //!< every state with a reduce: a consistent state's, else its most frequent one
    consistent  //!< only a consistent state: one reduce and no shift
    accepting   //!< no state: the accept already reads the end of input
}

//! The finished tables. `action[state * nterms + term]`: 0 = error, `1 + s` = shift to state s,
//! `-(1 + p)` = reduce by production p, `LALR_ACCEPT` on the end-of-input column `eof`.
//! `goto_nt[state * nrules + rule]` = the state after a reduce, or -1. A cell with more than one
//! action keeps the first in `action` and the others in `alt`, keyed by the cell index;
//! `conflicts` counts such cells and `first_conflict` names the first.
struct LalrTables {
    term_names : array<string>  //!< `eof` last, named `<end>`
    rule_names : array<string>  //!< the augmented start `<start>` last
    prods : array<Production>   //!< production 0 is `<start> ::= root`
    nterms : int                //!< declared terminals plus the end of input
    eof : int                   //!< `nterms - 1`
    nrules : int
    nstates : int
    action : array<int>
    alt : table<int; array<int>>
    goto_nt : array<int>
    root : int
    conflicts : int
    first_conflict : string
    err : string                //!< "" when the build succeeded, else why not
    err_rule : string           //!< the rule `err` is about, "" when it is about no rule
    default_reduction : DefaultReduction    //!< the value `defred` and `defaulted` were set under
    consistent : array<int>     //!< per state: the one production a consistent state reduces by, else -1
    defred : array<int>         //!< per state: the default reduction's production, or -1
    defaulted : array<bool>     //!< per state: every lookahead takes `defred`, so no token is read first
    no_default : table<int>     //!< cells a `%nonassoc` tie made errors: `defred` never fills them
    kernels : array<array<int2>> //!< per state: its kernel items, (production, dot) - `state_items`
}

let LALR_ACCEPT = 2147483647   //!< the end-of-input action that marks acceptance

//! Whether action `a` is a shift: positive, and not the accept.
def is_shift(a : int) : bool => a > 0 && a != LALR_ACCEPT

//! The action that reduces by table production `p`: the accept for production 0, the augmented start.
def reduce_action(p : int) : int => p == 0 ? LALR_ACCEPT : -(1 + p)

//! The production a negative action `a` reduces by: the inverse of `reduce_action` but for the accept.
def reduce_prod(a : int) : int => -1 - a

//! A terminal id as a right-hand-side symbol.
def term_sym(term : int) : int => term

//! A rule as a right-hand-side symbol.
def rule_sym(rule : int) : int => -(1 + rule)

def sym_is_rule(s : int) : bool => s < 0

def sym_rule_of(s : int) : int => -1 - s

//! The id of `name` in a name list and its index: its position, the name appended on first mention.
def intern(var names : array<string>; var index : table<string; int>; name : string) : int {
    let found = index?[name] ?? -1
    return found if (found >= 0)
    let id = length(names)
    names |> push(name)
    index[name] = id
    return id
}

//! The id of rule `name`, declared on first mention.
def rule_id(var gb : LalrBuilder; name : string) : int => intern(gb.rule_names, gb.rule_index, name)

//! The id of terminal `name`, declared on first mention.
def term_id(var gb : LalrBuilder; name : string) : int => intern(gb.term_names, gb.term_index, name)

//! Make terminal ids `0 .. count-1` exist; the ones not yet named are named `#<id>`.
def declare_terms(var gb : LalrBuilder; count : int) {
    for (i in range(length(gb.term_names), count)) {
        term_id(gb, "#{i}")
    }
}

//! Add `lhs -> rhs`; an empty `rhs` is the epsilon production.
def add_production(var gb : LalrBuilder; lhs : int; rhs : array<int>) {
    var p = Production(lhs = lhs)
    p.rhs := rhs
    gb.prods |> emplace(p)
}

struct private Item {
    prod : int
    dot : int
}

struct private LrState {
    kernel : array<Item>
    la : array<table<int>>          //!< per kernel item: lookahead terminals
    trans : table<int; int>         //!< symbol -> state
}

struct private Builder {
    prods : array<Production>
    nrules : int
    nterms : int
    item_base : array<int>          //!< per production: the dense id of its dot-0 item
    nullable : array<bool>
    first : array<table<int>>       //!< per rule: terminals that can start it
    by_lhs : array<array<int>>      //!< per rule: its productions
    states : array<LrState>
    state_index : table<string; int>
    first_cell : int = -1           //!< the first conflicting cell and the action that made it one
    first_want : int
}

//! the dense id of an item, one per (production, dot) pair
def private item_id(b : Builder; it : Item) : int => b.item_base[it.prod] + it.dot

[arch(at="../ARCHITECTURE.md#item-key")]
def private item_la_key(b : Builder; it : Item; la : int) : int64 =>
    int64(item_id(b, it)) * int64(b.nterms + 1) + int64(la)

def private compute_first(var b : Builder) {
    b.nullable |> resize(b.nrules)
    b.first |> resize(b.nrules)
    var changed = true
    while (changed) {
        changed = false
        for (p in b.prods) {
            var all_null = true
            for (s in p.rhs) {
                if (!sym_is_rule(s)) {
                    if (!(b.first[p.lhs] |> key_exists(s))) {
                        b.first[p.lhs] |> insert(s)
                        changed = true
                    }
                    all_null = false
                    break
                }
                let r = sym_rule_of(s)
                for (c in keys(b.first[r])) {
                    if (!(b.first[p.lhs] |> key_exists(c))) {
                        b.first[p.lhs] |> insert(c)
                        changed = true
                    }
                }
                if (!b.nullable[r]) {
                    all_null = false
                    break
                }
            }
            if (all_null && !b.nullable[p.lhs]) {
                b.nullable[p.lhs] = true
                changed = true
            }
        }
    }
}

// FIRST of `syms[from..]` followed by lookahead `la`, added into `out`
def private first_of_tail(b : Builder; syms : array<int>; from : int; la : int;
                          var out : table<int>) {
    for (i in range(from, length(syms))) {
        let s = syms[i]
        if (!sym_is_rule(s)) {
            out |> insert(s)
            return
        }
        let r = sym_rule_of(s)
        for (c in keys(b.first[r])) {
            out |> insert(c)
        }
        return if (!b.nullable[r])
    }
    out |> insert(la)
}

def private closure0(b : Builder; kernel : array<Item>) : array<Item> {
    var items := kernel
    var inscope seen : table<int>
    for (it in items) {
        seen |> insert(item_id(b, it))
    }
    var i = 0
    while (i < length(items)) {
        let it = items[i]
        let p & = unsafe(b.prods[it.prod])
        if (it.dot < length(p.rhs) && sym_is_rule(p.rhs[it.dot])) {
            for (q in b.by_lhs[sym_rule_of(p.rhs[it.dot])]) {
                let ni = Item(prod = q, dot = 0)
                if (!(seen |> key_exists(item_id(b, ni)))) {
                    seen |> insert(item_id(b, ni))
                    items |> push(ni)
                }
            }
        }
        i++
    }
    return <- items
}

def private kernel_key(b : Builder; kernel : array<Item>) : string {
    var inscope ids <- [for (it in kernel); item_id(b, it)]
    sort(ids)
    return join(ids, ",")
}

def private goto_kernel(b : Builder; closure : array<Item>; sym : int) : array<Item> {
    var out : array<Item>
    for (it in closure) {
        let p & = unsafe(b.prods[it.prod])
        if (it.dot < length(p.rhs) && p.rhs[it.dot] == sym) {
            out |> push(Item(prod = it.prod, dot = it.dot + 1))
        }
    }
    return <- out
}

def private state_of(var b : Builder; var kernel : array<Item>) : int {
    let key = kernel_key(b, kernel)
    let found = b.state_index?[key] ?? -1
    return found if (found >= 0)
    let id = length(b.states)
    var st : LrState
    st.kernel <- kernel
    st.la |> resize(length(st.kernel))
    b.states |> emplace(st)
    b.state_index[key] = id
    return id
}

def private build_lr0(var b : Builder) {
    var inscope start : array<Item>
    start |> push(Item(prod = 0, dot = 0))
    state_of(b, start)
    var i = 0
    while (i < length(b.states)) {
        var inscope closure <- closure0(b, b.states[i].kernel)
        var inscope syms : array<int>
        var inscope seen : table<int>
        for (it in closure) {
            let p & = unsafe(b.prods[it.prod])
            if (it.dot < length(p.rhs)) {
                let s = p.rhs[it.dot]
                if (!(seen |> key_exists(s))) {
                    seen |> insert(s)
                    syms |> push(s)
                }
            }
        }
        for (s in syms) {
            var inscope k <- goto_kernel(b, closure, s)
            let to = state_of(b, k)
            b.states[i].trans[s] = to
        }
        i++
    }
}

struct private Prop {
    from_state : int
    from_item : int
    to_state : int
    to_item : int
}

def private kernel_item_index(st : LrState; it : Item) : int {
    for (i, k in count(), st.kernel) {
        return i if (k.prod == it.prod && k.dot == it.dot)
    }
    return -1
}

// LR(1) closure of one item with lookahead `la0`: (item, lookahead) pairs
def private closure1(b : Builder; it0 : Item; la0 : int) : array<tuple<it : Item; la : int>> {
    var items : array<tuple<it : Item; la : int>>
    var inscope seen : table<int64>
    items |> push((it = it0, la = la0))
    seen |> insert(item_la_key(b, it0, la0))
    var i = 0
    while (i < length(items)) {
        let cur = items[i]
        let p & = unsafe(b.prods[cur.it.prod])
        if (cur.it.dot < length(p.rhs) && sym_is_rule(p.rhs[cur.it.dot])) {
            var inscope las : table<int>
            first_of_tail(b, p.rhs, cur.it.dot + 1, cur.la, las)
            for (q in b.by_lhs[sym_rule_of(p.rhs[cur.it.dot])]) {
                let ni = Item(prod = q, dot = 0)
                for (la in keys(las)) {
                    let key = item_la_key(b, ni, la)
                    if (!(seen |> key_exists(key))) {
                        seen |> insert(key)
                        items |> push((it = ni, la = la))
                    }
                }
            }
        }
        i++
    }
    return <- items
}

//! The propagation marker (the dragon book's #) is the column past the end of input.
def private hash_la(b : Builder) : int => b.nterms

[arch(at="../ARCHITECTURE.md#lookaheads")]
def private compute_lookaheads(var b : Builder) {
    var inscope props : array<Prop>
    let hash = hash_la(b)
    b.states[0].la[0] |> insert(b.nterms - 1)
    for (si in range(length(b.states))) {
        for (ki in range(length(b.states[si].kernel))) {
            var inscope cl <- closure1(b, b.states[si].kernel[ki], hash)
            for (c in cl) {
                let p & = unsafe(b.prods[c.it.prod])
                continue if (c.it.dot >= length(p.rhs))
                let to = b.states[si].trans[p.rhs[c.it.dot]]
                let ti = kernel_item_index(b.states[to], Item(prod = c.it.prod, dot = c.it.dot + 1))
                if (c.la == hash) {
                    let link = Prop(from_state = si, from_item = ki, to_state = to, to_item = ti)
                    props |> push(link)
                } else {
                    b.states[to].la[ti] |> insert(c.la)
                }
            }
        }
    }
    var changed = true
    while (changed) {
        changed = false
        for (pr in props) {
            for (la in keys(b.states[pr.from_state].la[pr.from_item])) {
                if (!(b.states[pr.to_state].la[pr.to_item] |> key_exists(la))) {
                    b.states[pr.to_state].la[pr.to_item] |> insert(la)
                    changed = true
                }
            }
        }
    }
}

//! `A ::= x y z` with rule and terminal names.
def describe_prod(t : LalrTables; p : int) : string {
    let pr & = unsafe(t.prods[p])
    return build_string() $(var w) {
        w |> write(t.rule_names[pr.lhs])
        w |> write(" ::=")
        for (s in pr.rhs) {
            w |> write(" ")
            w |> write(sym_is_rule(s) ? t.rule_names[sym_rule_of(s)] : t.term_names[s])
        }
    }
}

//! The kernel items of state `s` - the items its goto or the start made, not their closure - as
//! (table production, dot position) pairs: what was being parsed when the parser stood in `s`.
[arch(at="../ARCHITECTURE.md#state-items")]
def state_items(t : LalrTables; s : int) : array<int2> => <- clone_to_move(t.kernels[s])

//! An item in words: `expr ::= expr '+' . expr`.
[arch(at="../ARCHITECTURE.md#state-items")]
def describe_item(t : LalrTables; item : int2) : string {
    let pr & = unsafe(t.prods[item.x])
    return build_string() $(var w) {
        w |> write(t.rule_names[pr.lhs])
        w |> write(" ::=")
        for (s, i in pr.rhs, count()) {
            w |> write(i == item.y ? " . " : " ")
            w |> write(sym_is_rule(s) ? t.rule_names[sym_rule_of(s)] : t.term_names[s])
        }
        w |> write(" .") if (item.y == length(pr.rhs))
    }
}

//! A cell's action in words: `shift to 12`, `reduce A ::= x`, `accept`, `error`.
def describe_action(t : LalrTables; a : int) : string {
    if (a == LALR_ACCEPT) {
        return "accept"
    } elif (a > 0) {
        return "shift to {a - 1}"
    } elif (a < 0) {
        return "reduce {describe_prod(t, reduce_prod(a))}"
    }
    return "error"
}

def private add_action(var b : Builder; var t : LalrTables; si, la, want : int) {
    let cell = si * t.nterms + la
    let have = t.action[cell]
    if (have == 0) {
        t.action[cell] = want
        return
    }
    return if (have == want)
    if (t.alt |> key_exists(cell)) {
        for (a in t.alt[cell]) {
            return if (a == want)
        }
    } else {
        t.conflicts++
        if (b.first_cell < 0) {
            b.first_cell = cell
            b.first_want = want
        }
    }
    t.alt[cell] |> push(want)
}

// the one production state `si` completes when it has no terminal transition and completes nothing
// else, the augmented start excluded (its reduce is the accept, which reads the end of input); else -1
def private lone_reduce(b : Builder; si : int) : int {
    for (s in keys(b.states[si].trans)) {
        return -1 if (!sym_is_rule(s))
    }
    var found = -1
    var inscope cl <- closure0(b, b.states[si].kernel)
    for (it in cl) {
        continue if (it.dot < length(b.prods[it.prod].rhs))
        return -1 if (it.prod == 0 || found >= 0)
        found = it.prod
    }
    return found
}

// the reduce of the row of `state` most cells take, the lowest production on a tie; -1 for none
def private most_frequent_reduce(t : LalrTables; state : int) : int {
    var inscope counts : table<int; int>
    for (term in range(t.nterms)) {
        let a = t.action[state * t.nterms + term]
        if (a < 0) {
            counts[reduce_prod(a)] = (counts?[reduce_prod(a)] ?? 0) + 1
        }
    }
    var best = -1
    var max_count = 0
    for (p, n in keys(counts), values(counts)) {
        if (n > max_count || (n == max_count && p < best)) {
            best = p
            max_count = n
        }
    }
    return best
}

//! Set `defred` and `defaulted` of every state under `policy`, from `consistent`, the primary
//! actions and `no_default`; `build_lalr` and `resolve_precedence` call it on the tables they return.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def set_default_reductions(var t : LalrTables; policy : DefaultReduction) {
    t.default_reduction = policy
    t.defred |> resize(t.nstates)
    t.defaulted |> resize(t.nstates)
    for (s in range(t.nstates)) {
        var p = -1
        if (policy != DefaultReduction.accepting) {
            p = t.consistent[s]
            if (p < 0 && policy == DefaultReduction.most) {
                p = most_frequent_reduce(t, s)
            }
        }
        t.defred[s] = p
        var whole = p >= 0
        for (term in range(t.nterms)) {
            break if (!whole)
            let cell = s * t.nterms + term
            let a = t.action[cell]
            whole = (a == 0 || a == reduce_action(p)) && !(t.no_default |> key_exists(cell))
        }
        t.defaulted[s] = whole
    }
}

//! The action `state` takes on `term`: its cell's, else the reduce by `defred[state]` (as an action)
//! when the cell is empty and not a `%nonassoc` error, else 0; a negative `term`, a kind the grammar
//! does not know, has no cell: the default reduce, else 0. The one place a driver applies a default
//! reduction on a token it has read.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def lr_action(action, defred : array<int>; no_default : table<int>; nterms, state, term : int) : int {
    return defred[state] < 0 ? 0 : reduce_action(defred[state]) if (term < 0)
    let cell = state * nterms + term
    let a = action[cell]
    return a if (a != 0 || defred[state] < 0 || no_default |> key_exists(cell))
    return reduce_action(defred[state])
}

def private build_tables(var b : Builder; var t : LalrTables) {
    let hash = hash_la(b)
    t.nstates = length(b.states)
    t.action |> resize(t.nstates * t.nterms)
    t.goto_nt |> resize(t.nstates * t.nrules)
    for (g in t.goto_nt) {
        g = -1
    }
    t.consistent |> resize(t.nstates)
    for (si in range(length(b.states))) {
        t.consistent[si] = lone_reduce(b, si)
        for (s, to in keys(b.states[si].trans), values(b.states[si].trans)) {
            if (sym_is_rule(s)) {
                t.goto_nt[si * t.nrules + sym_rule_of(s)] = to
            } else {
                t.action[si * t.nterms + s] = 1 + to
            }
        }
        // a completed item reached through `#` takes every lookahead of its kernel item
        for (ki in range(length(b.states[si].kernel))) {
            var inscope cl <- closure1(b, b.states[si].kernel[ki], hash)
            for (c in cl) {
                let p & = unsafe(b.prods[c.it.prod])
                continue if (c.it.dot < length(p.rhs))
                let want = reduce_action(c.it.prod)
                if (c.la != hash) {
                    add_action(b, t, si, c.la, want)
                } else {
                    for (la in keys(b.states[si].la[ki])) {
                        add_action(b, t, si, la, want)
                    }
                }
            }
        }
    }
}

def private check_symbols(gb : LalrBuilder; root : int; var t : LalrTables) {
    let nrules = length(gb.rule_names)
    let nterms = length(gb.term_names)
    if (root < 0 || root >= nrules) {
        t.err = "root rule {root} is not a declared rule"
        return
    }
    for (i, p in count(), gb.prods) {
        if (p.lhs < 0 || p.lhs >= nrules) {
            t.err = "production {i} has left-hand side {p.lhs}, not a declared rule"
            return
        }
        for (s in p.rhs) {
            if (sym_is_rule(s) ? sym_rule_of(s) >= nrules : s >= nterms) {
                let what = sym_is_rule(s) ? "rule {sym_rule_of(s)}" : "terminal {s}"
                let lhs = gb.rule_names[p.lhs]
                t.err = "production {i} of '{lhs}' uses {what}, which is not declared"
                return
            }
        }
    }
}

// every rule the root reaches derives some terminal string; a rule it never reaches is not checked
def private check_well_formed(b : Builder; var t : LalrTables) {
    var inscope productive : array<bool>
    productive |> resize(b.nrules)
    var changed = true
    while (changed) {
        changed = false
        for (p in b.prods) {
            continue if (productive[p.lhs])
            var ok = true
            for (s in p.rhs) {
                if (sym_is_rule(s) && !productive[sym_rule_of(s)]) {
                    ok = false
                    break
                }
            }
            if (ok) {
                productive[p.lhs] = true
                changed = true
            }
        }
    }
    var inscope reach : array<bool>
    reach |> resize(b.nrules)
    var inscope todo : array<int>
    todo |> push(b.prods[0].lhs)
    reach[b.prods[0].lhs] = true
    while (!empty(todo)) {
        let r = todo[length(todo) - 1]
        todo |> pop()
        for (q in b.by_lhs[r]) {
            for (s in b.prods[q].rhs) {
                if (sym_is_rule(s) && !reach[sym_rule_of(s)]) {
                    reach[sym_rule_of(s)] = true
                    todo |> push(sym_rule_of(s))
                }
            }
        }
    }
    for (r in range(b.nrules)) {
        if (reach[r] && !productive[r]) {
            t.err = "rule '{t.rule_names[r]}' derives no terminal string"
            t.err_rule = t.rule_names[r]
            return
        }
    }
}

//! Build the LALR(1) tables of `gb` with `root` as the start rule, default reductions set under
//! `policy`. The result's `err` is non-empty for an undeclared symbol or a reachable rule that
//! derives no terminal string, and the tables are then empty. A conflict is not an error: every
//! action of the cell is kept (`alt`).
def build_lalr(gb : LalrBuilder; root : int; policy : DefaultReduction = DefaultReduction.most) : LalrTables {
    var t : LalrTables
    t.root = root
    t.term_names := gb.term_names
    t.term_names |> push("<end>")
    t.nterms = length(t.term_names)
    t.eof = t.nterms - 1
    t.rule_names := gb.rule_names
    let start_rule = length(t.rule_names)
    t.rule_names |> push("<start>")
    t.nrules = length(t.rule_names)
    check_symbols(gb, root, t)
    return <- t if (!empty(t.err))
    var inscope b = Builder(nrules = t.nrules, nterms = t.nterms)
    var p0 = Production(lhs = start_rule)
    p0.rhs |> push(rule_sym(root))
    b.prods |> reserve(length(gb.prods) + 1)
    b.prods |> emplace(p0)
    for (p in gb.prods) {
        var q = Production(lhs = p.lhs)
        q.rhs := p.rhs
        b.prods |> emplace(q)
    }
    b.by_lhs |> resize(b.nrules)
    b.item_base |> reserve(length(b.prods))
    var next_item = 0
    for (i, p in count(), b.prods) {
        b.by_lhs[p.lhs] |> push(i)
        b.item_base |> push(next_item)
        next_item += length(p.rhs) + 1
    }
    check_well_formed(b, t)
    if (empty(t.err)) {
        compute_first(b)
        build_lr0(b)
        compute_lookaheads(b)
        build_tables(b, t)
        set_default_reductions(t, policy)
        t.kernels <- [for (st in b.states); [for (it in st.kernel); int2(it.prod, it.dot)]]
    }
    t.prods <- b.prods
    if (b.first_cell >= 0) {
        t.first_conflict = describe_conflict(t, b.first_cell, b.first_want)
    }
    return <- t
}

//! A conflict in one line: the cell, by what its kept action is, and `want`, an action beside it.
def describe_conflict(t : LalrTables; cell, want : int) : string {
    let kind = is_shift(t.action[cell]) ? "shift/reduce" : "reduce/reduce"
    let on = t.term_names[cell % t.nterms]
    return "{kind} conflict in state {cell / t.nterms} on {on}: {describe_action(t, want)}"
}

//! The actions of the table cell `cell`, the kept one first.
def cell_actions(t : LalrTables; cell : int) : array<int> {
    var acts <- [t.action[cell]]
    t.alt |> get(cell) $(more) {
        acts |> push_from(more)
    }
    return <- acts
}

//! A cell's actions in words, the kept one first: `shift to 4 | reduce A ::= x`.
def describe_cell(t : LalrTables; cell : int) : string {
    var inscope acts <- cell_actions(t, cell)
    var inscope words <- [for (a in acts); describe_action(t, a)]
    return join(words, " | ")
}

//! Every conflicting cell in words, one line each: the state, the terminal, then every action.
def describe_conflicts(t : LalrTables) : array<string> {
    var inscope cells <- [for (c in keys(t.alt)); c]
    sort(cells)
    return <- [for (c in cells); "state {c / t.nterms} on {t.term_names[c % t.nterms]}: {describe_cell(t, c)}"]
}

//! What `lr_parse` found: acceptance, or where it stopped and what it would have taken there.
struct LrParse {
    ok : bool
    pos : int                   //!< the refused token's index; `length(tokens)` at the end of input
    state : int                 //!< the state that refused it
    token : int                 //!< the refused terminal id (`eof` at the end of input)
    expected : array<int>       //!< terminal ids the parser would have taken at `pos`, ascending,
                                //!< from the stack the refused token was read on
    reductions : array<int>     //!< the productions reduced, in order (indexes into `prods`)
    reads : array<int>          //!< per reduction: the tokens read when it ran, the end of input counted
    read : int                  //!< the tokens read in all, the end of input counted
    err : string
}

// reduce `stack` by production `p`; false when the goto is missing
def private reduce_on(t : LalrTables; var stack : array<int>; p : int) : bool {
    stack |> resize(length(stack) - length(t.prods[p].rhs))
    let to = t.goto_nt[stack[length(stack) - 1] * t.nrules + t.prods[p].lhs]
    return false if (to < 0)
    stack |> push(to)
    return true
}

//! The most reductions `lr_parse` runs between two shifts.
let LR_MAX_REDUCES = 1000000

//! The action a driver holding no token takes in `state` without reading one: the reduce by
//! `defred[state]` when the state is `defaulted` and fewer than `LR_MAX_REDUCES` reduces ran since the
//! last shift, else 0 - the driver then reads a token and takes its cell through `lr_action`.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def lr_no_read_action(defaulted : array<bool>; defred : array<int>; state : int; held : bool; reduces : int) : int {
    return 0 if (held || !defaulted[state] || reduces >= LR_MAX_REDUCES)
    return reduce_action(defred[state])
}

//! Whether `term` is shifted or accepted from `stack` after its reduce chain - whether it is in
//! `lr_expected(..., stack)` - by one walk over one copy of the stack.
def lr_takes(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
             stack : array<int>; term : int) : bool {
    var inscope probe := stack
    return lr_takes_on(action, goto_nt, lhs, len, nterms, nrules, probe, term)
}

//! `lr_takes` walking `probe` itself, a copy of the stack the caller owns: the walk leaves it cut
//! and rewritten.
def lr_takes_on(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                var probe : array<int>; term : int) : bool {
    for (_ in range(LR_MAX_REDUCES)) {
        let a = action[probe[length(probe) - 1] * nterms + term]
        return a > 0 if (a >= 0)
        let p = reduce_prod(a)
        let depth = length(probe) - len[p]
        let to = goto_nt[probe[depth - 1] * nrules + lhs[p]]
        return false if (to < 0)
        probe |> resize(depth + 1)
        probe[depth] = to
    }
    return false
}

//! `lr_takes` over the stack a token was read on - `states[0 .. low)`, then `saved[0 .. nsaved)`
//! last kept first, as `lr_stack_at_read` lays it out - read where it lies, not copied: a reduce
//! that cuts into it writes the goto in `probe`, which holds the walk's entries from `fixed` up.
[arch(at="../ARCHITECTURE_ERRORS.md#end-before")]
def lr_takes_at_read(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                     states : array<int>; low : int; saved : array<int>; nsaved : int;
                     var probe : array<int>; term : int) : bool {
    var fixed = low + nsaved
    var size = fixed
    for (_ in range(LR_MAX_REDUCES)) {
        let top = read_stack_entry(states, low, saved, nsaved, probe, fixed, size - 1)
        let a = action[top * nterms + term]
        return a > 0 if (a >= 0)
        let p = reduce_prod(a)
        let depth = size - len[p]
        let to = goto_nt[read_stack_entry(states, low, saved, nsaved, probe, fixed, depth - 1) * nrules + lhs[p]]
        return false if (to < 0)
        if (depth < fixed) {
            fixed = depth
        }
        let k = depth - fixed
        if (k >= length(probe)) {
            grow_probe(probe, k)
        }
        probe[k] = to
        size = depth + 1
    }
    return false
}

//! `probe` grown to hold entry `k`: once per new depth of the walk, never on a warm context
[cold_path]
def private grow_probe(var probe : array<int>; k : int) {
    probe |> resize(k + 1)
}

//! entry `i` of `lr_takes_at_read`'s walk: `probe` from `fixed` up, below it the read-time stack
def private read_stack_entry(states : array<int>; low : int; saved : array<int>; nsaved : int;
                             probe : array<int>; fixed, i : int) : int {
    return probe[i - fixed] if (i >= fixed)
    return i < low ? states[i] : saved[nsaved - 1 - (i - low)]
}

//! The left-hand side and the length of every production of `t`: the per-production columns
//! `lr_expected` and a `[bison]` parser's driver read.
def prod_columns(t : LalrTables) : tuple<lhs : array<int>; len : array<int>> =>
    <- (lhs <- [for (pr in t.prods); pr.lhs], len <- [for (pr in t.prods); length(pr.rhs)])

//! The terminals some reduce chain from `stack` ends in a shift or accept for, ascending: the
//! tables as flat arrays (`action`, `goto_nt`, the left-hand side and length of every production,
//! `nterms`, `nrules`), so `lr_parse` and a `[bison]` parser's emitted globals share one walk.
def lr_expected(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                stack : array<int>) : array<int> =>
    <- [for (x in range(nterms)); x;
        where lr_takes(action, goto_nt, lhs, len, nterms, nrules, stack, x)]

//! Before a reduce cuts `stack` down to `depth`: every state under `low` the cut removes goes to
//! `saved`, last removed first, and `low` follows the cut. `low` is `length(stack)` and `saved`
//! empty when a token is read, so `stack[0 .. low)` and `saved` keep the stack it was read on.
def lr_keep_popped(stack : array<int>; var low : int&; var saved : array<int>; depth : int) {
    while (low > depth) {
        low--
        saved |> push(stack[low])
    }
}

//! The state stack as it stood when the current token was read: `stack[0 .. low)`, then the
//! states `lr_keep_popped` saved, in stack order.
def lr_stack_at_read(stack : array<int>; low : int; saved : array<int>) : array<int> {
    var out : array<int>
    out |> reserve(low + length(saved))
    for (i in range(low)) {
        out |> push(stack[i])
    }
    for (k in range(length(saved))) {
        out |> push(saved[length(saved) - 1 - k])
    }
    return <- out
}

//! Run the tables over `tokens` (terminal ids, the end of input implied) with one stack, taking the
//! primary action of a conflicting cell (`action`, never `alt`), and reading a token only when the
//! state is not defaulted (`#default-reductions`).
[arch(at="../ARCHITECTURE.md#driver")]
def lr_parse(t : LalrTables; tokens : array<int>) : LrParse {
    var res : LrParse
    if (!empty(t.err)) {
        res.err = t.err
        return <- res
    }
    var inscope stack : array<int>
    stack |> push(0)
    var pos = 0
    var reduces = 0
    var low = 1
    var inscope saved : array<int>
    var term = -1
    var held = false
    while (true) {
        let top = stack[length(stack) - 1]
        var a = lr_no_read_action(t.defaulted, t.defred, top, held, reduces)
        if (a == 0) {
            if (!held) {
                term = pos < length(tokens) ? tokens[pos] : t.eof
                held = true
                res.read++
                low = length(stack)
                saved |> clear()
            }
            let known = pos >= length(tokens) || (term >= 0 && term < t.eof)
            a = lr_action(t.action, t.defred, t.no_default, t.nterms, top, known ? term : -2)
        }
        if (a == LALR_ACCEPT) {
            res.ok = true
            return <- res
        } elif (a > 0) {
            stack |> push(a - 1)
            pos++
            reduces = 0
            held = false
        } elif (a < 0 && reduces < LR_MAX_REDUCES) {
            let p = reduce_prod(a)
            res.reductions |> push(p)
            res.reads |> push(res.read)
            reduces++
            lr_keep_popped(stack, low, saved, length(stack) - length(t.prods[p].rhs))
            if (!reduce_on(t, stack, p)) {
                res.err = "no goto after reducing {describe_prod(t, p)}"
                return <- res
            }
        } else {
            res.pos = pos
            res.state = top
            res.token = term
            var inscope cols <- prod_columns(t)
            var inscope at_read <- lr_stack_at_read(stack, low, saved)
            res.expected <- lr_expected(t.action, t.goto_nt, cols.lhs, cols.len, t.nterms, t.nrules,
                                        at_read)
            let why = a < 0 ? "reduce loop" : "unexpected terminal {term}"
            res.err = "{why} in state {top}"
            return <- res
        }
    }
    return <- res
}
