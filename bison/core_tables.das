options gen2
options indenting = 4
options strict_smart_pointers = true

module core_tables shared public

require bison/lalr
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
