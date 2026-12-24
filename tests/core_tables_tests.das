options gen2
options indenting = 4
// the heap test reads the live heap, which only this heap counts exactly
options persistent_heap = true

require dastest/testing_boost public
require bison/core_tables
require bison/lalr
require bison/prec
require ../daslr1/_pinned/lr1_core.das
require daslib/strings_boost
require _lalr_fixtures

//! `S: A x; A: a` - productions by `prod`, in order; the terminals of `terms` take the first ids
def private grammar(text : string; terms : string = "") : LalrBuilder {
    var gb : LalrBuilder
    for (w in split(terms, " ")) {
        term_id(gb, w) if (!empty(w))
    }
    for (line in split(text, ";")) {
        let at = find(line, ":")
        prod(gb, strip(slice(line, 0, at)), slice(line, at + 1))
    }
    return <- gb
}

def private rule_of(gb : LalrBuilder; name : string) : int => gb.rule_index?[name] ?? -1

def private core_most(gb : LalrBuilder; root : int) : LalrTables => <- build_lalr_core(gb, root, DefaultReduction.most)

//! `build_lalr`'s raw tables under the adapter's own rule: the reduces of a cell by ascending production
def private ascending(var t : LalrTables) {
    for (cell in [for (c in keys(t.alt)); c]) {
        var inscope acts <- cell_actions(t, cell)
        sort(acts)
        let last = length(acts) - 1
        t.action[cell] = acts[last]
        t.alt[cell] <- [for (i in range(last)); acts[last - 1 - i]]
    }
    set_default_reductions(t, t.default_reduction) if (empty(t.err))
}

//! the two builders over `gb` from `root` under every policy: the raw tables are the same once `build_lalr`'s cells are
//! `ascending`, without that they are the same exactly when not `reordered`, and precedence resolves both to the same
//! tables. The raw `first_conflict` follows a rule of the adapter's own, `test_core_first_conflict`
def private same_tables(t : T?; what : string; gb : LalrBuilder; root : int; reordered : bool = false) {
    for (policy in [DefaultReduction.most, DefaultReduction.consistent, DefaultReduction.accepting]) {
        var today <- build_lalr(gb, root, policy)
        let core <- build_lalr_core(gb, root, policy)
        if (empty(today.err)) {
            let diff = tables_diff(resolve_precedence(core, gb).tables, resolve_precedence(today, gb).tables)
            t |> equal(diff, "", "{what} resolved, {policy}")
        }
        t |> equal(empty(core.first_conflict), empty(today.first_conflict), what)
        today.first_conflict = core.first_conflict
        let raw = tables_diff(core, today)
        t |> equal(!empty(raw), reordered, "{what}, {policy}: {raw}")
        ascending(today)
        t |> equal(tables_diff(core, today), "", "{what} ascending, {policy}")
    }
}

[test(description = "build_lalr_core returns build_lalr's tables, raw and resolved, under every lr.default-reduction value: shift/reduce, reduce/reduce and accept/reduce cells, a production given three times, states whose kept actions agree and whose others do not, two reduces on two lookaheads, epsilon chains, an unreachable rule, precedence")]
def test_core_builds_the_same_tables(t : T?) {
    for (text, terms in ["S: x", "S: A x; A: a; Dead: A Dead", "S: if C then S; S: if C then S else S; S: other; C: cond",
                         "S: T; S: T y; T: S; T: x", "S: S S x; S: ", "S: A z; A: x y; A: x y; A: x y",
                         "S: A B C; A: ; A: B; B: ; B: C; C: ; C: z", "S: A x; S: A y; S: B y; A: c; B: c",
                         "S: A x; S: B y; A: a; B: a"],
                        ["", "", "", "x y", "", "x y z", "", "c x y", ""]) {
        let gb <- grammar(text, terms)
        same_tables(t, text, gb, rule_of(gb, "S"))
    }
    var gb <- grammar("E: E + E; E: E < E; E: E * E; E: - E; E: num")
    prec_nonassoc(gb, [term_id(gb, "<")])
    prec_left(gb, [term_id(gb, "+")])
    prec_right(gb, [term_id(gb, "UMINUS")])
    prec_of_production(gb, 3, term_id(gb, "UMINUS"))
    same_tables(t, "precedence", gb, 0)
}

[test(description = "build_lalr_core keeps the ids of a builder two of whose rules or terminals have one name, on a grammar that builds and on one refused for the second rule of the name")]
def test_core_keeps_equal_names_apart(t : T?) {
    for (second in [term_sym(1), rule_sym(2)]) {
        var gb = LalrBuilder(term_names <- ["x", "y"], rule_names <- ["S", "A", "A"])
        add_production(gb, 0, [rule_sym(1), 0])
        add_production(gb, 0, [rule_sym(2), 1])
        add_production(gb, 1, [0])
        add_production(gb, 2, [second, 1])
        same_tables(t, "two rules A, {second}", gb, 0)
    }
    var gb = LalrBuilder(term_names <- ["x", "x", "y"], rule_names <- ["S", "A"])
    let none : array<int>
    for (term in range(3)) {
        add_production(gb, 0, [rule_sym(1), term])
    }
    add_production(gb, 1, [1, 2])
    add_production(gb, 1, none)
    same_tables(t, "two terminals x", gb, 0)
}

[test(description = "build_lalr_core refuses what build_lalr refuses, with its text and its other fields under every lr.default-reduction value: a wrong root, an undeclared left side, rule or terminal, a root deriving no terminal string")]
def test_core_refuses_the_same(t : T?) {
    for (root in [3, -1]) {
        same_tables(t, "root {root}", grammar("S: x"), root)
    }
    for (lhs, sym in [5, 0, 0], [term_sym(0), rule_sym(5), term_sym(7)]) {
        var gb <- grammar("S: x")
        add_production(gb, lhs, [sym])
        same_tables(t, "{lhs} ::= {sym}", gb, 0)
        t |> success(!empty(core_most(gb, 0).err))
    }
    let gb <- grammar("S: x; R: R y; R: S R")
    same_tables(t, "no terminal string", gb, rule_of(gb, "R"))
    t |> equal(core_most(gb, rule_of(gb, "R")).err_rule, "R")
}

[test(description = "a grammar that declares no terminal gets build_lalr's tables and refusals from build_lalr_core, the end of input its one column; with a terminal declared that no rule uses it gets them too, two columns wide")]
def test_core_without_terminals(t : T?) {
    for (terms, width in ["", "unused"], [1, 2]) {
        for (text in ["S: P; S: Q; P: ; Q: ", "S: S"]) {
            let gb <- grammar(text, terms)
            same_tables(t, "{text}, terminals '{terms}'", gb, rule_of(gb, "S"))
            t |> equal(core_most(gb, rule_of(gb, "S")).nterms, width)
        }
        var undeclared <- grammar("S: ", terms)
        add_production(undeclared, 0, [rule_sym(5)])
        same_tables(t, "undeclared rule", undeclared, 0)
        same_tables(t, "wrong root", undeclared, 3)
    }
}

[test(description = "a reduce/reduce cell of build_lalr_core lists its reduces by ascending production where build_lalr has the order its closures meet them in: a unit cycle, a later production met first, three reduces of which build_lalr's order is neither, two conflicting lookaheads and 65 and 257 of them")]
def test_core_orders_reduces(t : T?) {
    for (text, cell, today, core in ["A: B; S: B; B: A; B: x", "S: A y; S: B y; B: x; A: x", "A: B; S: B z; S: B; B: A; B: x",
                                     "A: c; B: c; S: a B d; S: a A d",
                                     "X: ; P: ; Q: ; S: T p; S: T q; T: x U; U: P; U: X q; U: Q"],
                                    [int2(2, 1), int2(4, 0), int2(2, 2), int2(5, 2), int2(3, 1)],
                                    [[-3, -2], [-5, -4], [-4, -2], [-3, -2], [-3, -2, -4]],
                                    [[-2, -3], [-4, -5], [-2, -4], [-2, -3], [-2, -3, -4]]) {
        let gb <- grammar(text)
        let root = rule_of(gb, "S")
        same_tables(t, text, gb, root, true)
        let a <- build_lalr(gb, root)
        let b <- core_most(gb, root)
        t |> equal(cell_actions(a, cell.x * a.nterms + cell.y), today, text)
        t |> equal(cell_actions(b, cell.x * b.nterms + cell.y), core, text)
    }
    for (text in ["A: c; B: c; S: a B e; S: a A d; S: b B d; S: b A e", "A: c; B: c; S: a B d; S: a B e; S: a A d; S: a A e",
                  "S: S x; S: x S; S: x; S: "]) {
        let gb <- grammar(text)
        same_tables(t, text, gb, rule_of(gb, "S"), true)
    }
    for (n in [64, 65, 257]) {
        var gb : LalrBuilder
        for (i in range(n)) {
            prod(gb, "S", "B t{i}")
            prod(gb, "S", "A t{i}")
        }
        prod(gb, "A", "c")
        prod(gb, "B", "c")
        same_tables(t, "{n} lookaheads", gb, rule_of(gb, "S"), true)
    }
}

[test(description = "the raw first_conflict of build_lalr_core is the lowest conflicting cell with its second action, where build_lalr has the first its walk meets: operators whose ids run against their productions, and a cell of three reduces")]
def test_core_first_conflict(t : T?) {
    let ops <- grammar("E: E + E; E: E - E; E: E * E; E: E / E; E: n", "n / * - +")
    same_tables(t, "operators", ops, 0)
    t |> equal(build_lalr(ops, 0).first_conflict, "shift/reduce conflict in state 7 on +: reduce E ::= E + E")
    t |> equal(core_most(ops, 0).first_conflict, "shift/reduce conflict in state 7 on /: reduce E ::= E + E")
    let three <- grammar("X: ; P: ; Q: ; S: T p; S: T q; T: x U; U: P; U: X q; U: Q")
    t |> equal(core_most(three, rule_of(three, "S")).first_conflict, "reduce/reduce conflict in state 3 on p: reduce Q ::=")
}

[test(description = "the kernel items of build_lalr_core's tables come in the order the state's closure met them, which is not production order, and describe_item words them")]
def test_core_item_order(t : T?) {
    let gb <- grammar("A: a; S: B y; S: A x; B: a")
    let tb <- core_most(gb, rule_of(gb, "S"))
    let after_a = tb.action[gb.term_index?["a"] ?? -1] - 1
    t |> equal(state_items(tb, after_a), [int2(4, 1), int2(1, 1)])
    t |> equal([for (it in state_items(tb, after_a)); describe_item(tb, it)], ["B ::= a .", "A ::= a ."])
}

[test(description = "build_lalr_core leaves no live heap of its own: 10 and then 20 calls leave what the same calls of the pinned core alone leave, on a grammar with conflicts and on one deriving no terminal string, and nothing at all on an undeclared symbol and on a grammar without a terminal")]
def test_core_heap(t : T?) {
    for (text in ["S: S S; S: x", "S: S S; S: x S"]) {
        let gb <- grammar(text)
        var inscope cg : lr1_core::GrammarBuilder
        lr1_core::rule_id(cg, "S")
        lr1_core::term_id(cg, "x")
        lr1_core::add_production(cg, 0, [sym_rule(0), sym_rule(0)])
        lr1_core::add_production(cg, 0, text == "S: S S; S: x" ? [sym_term(0)] : [sym_term(0), sym_rule(0)])
        for (n in [3, 10, 20]) {
            let alone = heap_left(n) {
                var inscope g <- lr1_core::build_grammar(cg, 0)
            }
            let adapted = heap_left(n) {
                var inscope tb <- core_most(gb, 0)
            }
            t |> equal(adapted, alone, "{text}, {n} calls") if (n > 3)
        }
    }
    for (text, root in ["S: x", "S: ", "S: S"], [9, 0, 0]) {
        let gb <- grammar(text)
        expect_heap_flat(t, "{text}, root {root}") {
            var inscope tb <- core_most(gb, root)
        }
    }
}
