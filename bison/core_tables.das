options gen2
options indenting = 4
options strict_smart_pointers = true

module core_tables shared public

require bison/lalr
require bison/prec
require math
require ../daslr1/_pinned/lr1_core.das

// `build_lalr`'s tables from the pinned dasLR1 core. A function marked PRESENTATION chooses an order or a wording
// the core leaves open; CORE-GAP marks what the core cannot do.

//! The builder's grammar as the core's, ids unchanged. The names are copied and not declared one by one: two ids may
//! carry one name.
def private core_grammar(gb : LalrBuilder) : lr1_core::GrammarBuilder {
    var cg : lr1_core::GrammarBuilder
    cg.term_names := gb.term_names
    cg.rule_names := gb.rule_names
    cg.prods |> reserve(length(gb.prods))
    for (p in gb.prods) {
        var rhs <- [for (s in p.rhs); sym_is_rule(s) ? sym_rule(sym_rule_of(s)) : sym_term(s)]
        lr1_core::add_production(cg, p.lhs, rhs)
    }
    return <- cg
}

//! PRESENTATION: the end of input is the last terminal, named `<end>`; the core's last column has no name.
def private name_symbols(var t : LalrTables; gb : LalrBuilder) {
    t.term_names := gb.term_names
    t.term_names |> push("<end>")
    t.nterms = length(t.term_names)
    t.eof = t.nterms - 1
    t.rule_names := gb.rule_names
    t.rule_names |> push("<start>")
    t.nrules = length(t.rule_names)
}

//! PRESENTATION: the actions of a conflicting cell, a shift first, then the reduces by ascending production. That is the
//! descending order of the codes: a reduce's falls as its production rises, a shift's and the accept's are positive.
def private order_cells(var t : LalrTables) {
    for (cell, more in keys(t.alt), values(t.alt)) {
        more |> push(t.action[cell])
        sort(more)
        let rest = length(more) - 1
        t.action[cell] = more[rest]
        more |> pop()
        for (i in range(rest / 2)) {
            swap(more[i], more[rest - 1 - i])
        }
    }
}

//! PRESENTATION: the core sets no default reductions; `consistent` is what `set_default_reductions` starts from. In a
//! well-formed grammar every completed item has a lookahead, so the row holds every production the state completes.
def private lone_production(t : LalrTables; state : int) : int {
    var found = -1
    for (cell in range(state * t.nterms, (state + 1) * t.nterms)) {
        let a = t.action[cell]
        continue if (a == 0)
        let p = reduce_prod(a)
        return -1 if (a > 0 || (found >= 0 && found != p) || t.alt |> key_exists(cell))
        found = p
    }
    return found
}

//! PRESENTATION: conflicts are counted by cell, and the first is the lowest cell with its second action; `build_lalr`
//! names the first its walk meets.
def private count_conflicts(var t : LalrTables) {
    t.conflicts = length(t.alt)
    return if (t.conflicts == 0)
    var first = length(t.action)
    for (cell in keys(t.alt)) {
        first = min(first, cell)
    }
    t.alt |> get(first) $(more) {
        t.first_conflict = describe_conflict(t, first, more[0])
    }
}

//! `build_lalr` over the pinned dasLR1 core: the same tables, but for the order of the reduces in a reduce/reduce cell
//! and what follows from it before precedence. The kernel items are the core's in the core's order, so `describe_item`
//! words them as it does `build_lalr`'s.
[arch(at="../ARCHITECTURE.md#core-adapter")]
def build_lalr_core(gb : LalrBuilder; root : int; policy : DefaultReduction) : LalrTables {
    // CORE-GAP, TEMPORARY (lookibed/daScript issues 131 and 130): the core reads a grammar that declares no terminal as
    // one over bytes, with a column of its own, and panics there on an undeclared symbol
    return <- build_lalr(gb, root, policy) if (empty(gb.term_names))
    var inscope cg <- core_grammar(gb)
    var inscope g <- lr1_core::build_grammar(cg, root)
    var t = LalrTables(root = root, err = g.err, err_rule = g.err_rule)
    name_symbols(t, gb)
    t.prods <- [for (p in g.prods); lalr::Production(lhs = p.lhs, rhs := p.rhs)]
    return <- t if (!empty(t.err))
    t.nstates = g.nstates
    t.action <- g.action
    t.alt <- g.alt
    t.goto_nt <- g.goto_nt
    order_cells(t)
    count_conflicts(t)
    t.consistent <- [for (s in range(t.nstates)); lone_production(t, s)]
    set_default_reductions(t, policy)
    t.kernels <- [for (s in range(t.nstates)); lr_state_items(g, s)]
    return <- t
}

//! What the two builders' tables of one grammar differ in: `failure` is the first difference in words, "" for none, and
//! `notes` are the differences in what each builder chooses for itself.
struct TablesDiff {
    failure : string
    notes : array<string>
}

def private differ(what, today, core : string) : string => "{what}: build_lalr has {today}, the dasLR1 core has {core}"

//! what the cells are counted by: the refusal, the sizes, then every symbol and production
def private head_rows(t : LalrTables) : array<tuple<what : string; text : string>> {
    var rows : array<tuple<what : string; text : string>>
    rows |> push((what = "the refusal", text = "'{t.err}' about rule '{t.err_rule}'"))
    let sizes = "{t.nterms} terminals, the end {t.eof}, {t.nrules} rules, {length(t.prods)} productions, root {t.root}"
    rows |> push((what = "the sizes", text = "{sizes}, default_reduction {t.default_reduction}"))
    for (n, i in t.term_names, count()) {
        rows |> push((what = "terminal {i}", text = n))
    }
    for (n, i in t.rule_names, count()) {
        rows |> push((what = "rule {i}", text = n))
    }
    for (p, i in t.prods, count()) {
        rows |> push((what = "production {i}", text = "{p.lhs} ::= {p.rhs}"))
    }
    return <- rows
}

//! the first cell of state `s` whose actions differ, "" for none; before precedence, in `raw` tables, a cell whose actions
//! are the same in another order goes to `notes`
def private cell_difference(a, b : LalrTables; s : int; raw : bool; var notes : array<string>) : string {
    for (term in range(a.nterms)) {
        let cell = s * a.nterms + term
        let what = "state {s} on {a.term_names[term]}"
        if (key_exists(a.no_default, cell) != key_exists(b.no_default, cell)) {
            return differ("{what}, closed to the default", "{key_exists(a.no_default, cell)}", "{key_exists(b.no_default, cell)}")
        }
        var inscope x <- cell_actions(a, cell)
        var inscope y <- cell_actions(b, cell)
        continue if ("{x}" == "{y}")
        let words = differ(what, describe_cell(a, cell), describe_cell(b, cell))
        sort(x)
        sort(y)
        return words if (!raw || "{x}" != "{y}")
        notes |> push("{words}; the same actions in another order")
    }
    return ""
}

//! the first difference of state `s` outside its cells, "" for none; the defaults follow the order of a cell's actions, so
//! they are compared after precedence
def private row_difference(a, b : LalrTables; s : int; raw : bool) : string {
    for (rule in range(a.nrules)) {
        let x = a.goto_nt[s * a.nrules + rule]
        let y = b.goto_nt[s * a.nrules + rule]
        return differ("state {s} after rule {a.rule_names[rule]}", "state {x}", "state {y}") if (x != y)
    }
    let what = "state {s}, "
    return differ("{what}its one production", "{a.consistent[s]}", "{b.consistent[s]}") if (a.consistent[s] != b.consistent[s])
    let x = "{a.kernels[s]}"
    let y = "{b.kernels[s]}"
    return differ("{what}kernel items (production, dot)", x, y) if (x != y)
    return "" if (raw)
    return differ("{what}default reduction", "{a.defred[s]}", "{b.defred[s]}") if (a.defred[s] != b.defred[s])
    let same = a.defaulted[s] == b.defaulted[s]
    return same ? "" : differ("{what}reduces unread", "{a.defaulted[s]}", "{b.defaulted[s]}")
}

//! `build_lalr`'s tables `a` against the core's `b`, state by state. In `raw` tables, those before precedence, the order of
//! a cell's actions and the wording of `first_conflict` are each builder's own and go to `notes`.
def compare_tables(a, b : LalrTables; raw : bool) : TablesDiff {
    var d : TablesDiff
    for (x, y in head_rows(a), head_rows(b)) {
        return <- TablesDiff(failure = differ(x.what, x.text, y.text)) if (x.text != y.text)
    }
    for (s in range(min(a.nstates, b.nstates))) {
        d.failure = cell_difference(a, b, s, raw, d.notes)
        return <- d if (!empty(d.failure))
        d.failure = row_difference(a, b, s, raw)
        return <- d if (!empty(d.failure))
    }
    let x = "{a.nstates} states, {a.conflicts} conflicts"
    let y = "{b.nstates} states, {b.conflicts} conflicts"
    if (x != y) {
        d.failure = differ("the counts", x, y)
    } elif (a.first_conflict != b.first_conflict) {
        let words = differ("the first conflict", "'{a.first_conflict}'", "'{b.first_conflict}'")
        if (raw) {
            d.notes |> push(words)
        } else {
            d.failure = words
        }
    }
    return <- d
}

//! The two builders' raw tables of `gb`, then what precedence resolves them to.
[arch(at="../ARCHITECTURE.md#builder-option")]
def compare_builders(today, core : LalrTables; gb : LalrBuilder) : TablesDiff {
    var d <- compare_tables(today, core, true)
    return <- d if (!empty(d.failure) || !empty(today.err))
    let a <- resolve_precedence(today, gb)
    let b <- resolve_precedence(core, gb)
    let resolved <- compare_tables(a.tables, b.tables, false)
    d.failure = empty(resolved.failure) ? "" : "after precedence, {resolved.failure}"
    return <- d
}
