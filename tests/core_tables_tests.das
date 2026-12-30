options gen2
options indenting = 4
// the heap test reads the live heap, which only this heap counts exactly
options persistent_heap = true

require dastest/testing_boost public
require bison/core_tables
require bison/lalr
require bison/prec
require daslib/strings_boost
require _lalr_fixtures
require _child_run
require ../daslr1/_pinned/lr1/lr1_core.das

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

[test(description = "a grammar that declares no terminal gets build_lalr's tables and refusals from build_lalr_core, the end of input its one column; with a terminal declared that no rule uses it gets them too, two columns wide; its reduce/reduce cell in the core's ascending order shows that the core built it")]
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
        let cycle <- grammar("A: B; S: B; B: A; B: ", terms)
        same_tables(t, "unit cycle, terminals '{terms}'", cycle, rule_of(cycle, "S"), true)
    }
}

[test(description = "a grammar that declares no terminal is refused with build_lalr's text for a terminal, a rule or a left side it does not declare, in a rule the root does not reach too")]
def test_core_refuses_without_terminals(t : T?) {
    for (lhs, sym in [0, 0, 0, 9, -1, 1, 0], [term_sym(0), term_sym(7), term_sym(256), rule_sym(0), rule_sym(0), term_sym(0), rule_sym(2)]) {
        var gb <- grammar("S: ; D: ")
        add_production(gb, lhs, [sym])
        same_tables(t, "{lhs} ::= {sym}", gb, 0)
        t |> success(find(core_most(gb, 0).err, "declared") >= 0, "{lhs} ::= {sym}: {core_most(gb, 0).err}")
    }
}

[test(description = "empty rules that reduce in one state of a grammar without a terminal: two, three, in two states, one production twice; build_lalr_core orders the cell by production and precedence resolves both builders' tables to the same parse")]
def test_core_orders_empty_reduces(t : T?) {
    let none : array<int>
    for (text, reordered in ["A: ; B: ; S: B; S: A", "C: ; A: ; B: ; S: B; S: C; S: A", "A: ; B: ; T: B; T: A; S: T T", "S: ; S: ; S: A; A: "],
                            [true, true, true, false]) {
        let gb <- grammar(text)
        let root = rule_of(gb, "S")
        same_tables(t, text, gb, root, reordered)
        let today <- lr_parse(resolve_precedence(build_lalr(gb, root), gb).tables, none)
        let core <- lr_parse(resolve_precedence(core_most(gb, root), gb).tables, none)
        t |> success(core.ok, text)
        t |> equal("{core.reductions}", "{today.reductions}", text)
    }
}

[test(description = "tables of a grammar that derives the empty string alone take no token and refuse any, declared or not, expecting the end of input: nullable rules in a row, right recursion, doubling, 60 nullables in one production, terminals only in unreachable rules")]
def test_core_parses_the_empty_string(t : T?) {
    let none : array<int>
    let row = join([for (i in range(60)); "N{i}"], " ")
    let sixty = "S: {row}; " + join([for (i in range(60)); "N{i}: "], "; ")
    for (text in ["S: A B A; A: ; B: ", "S: A S; S: ; A: ", "S: S S; S: ", sixty, "S: A; A: ; D: x E; E: y D"]) {
        let gb <- grammar(text)
        same_tables(t, text, gb, rule_of(gb, "S"))
        let tb <- resolve_precedence(core_most(gb, rule_of(gb, "S")), gb).tables
        t |> success(lr_parse(tb, none).ok, text)
        for (id in [0, -1]) {
            let r <- lr_parse(tb, [id])
            // no reduce chain shifts a token here, the end of input alone is accepted - spec: ARCHITECTURE.md:187
            t |> equal(r.ok, false, "{text} on {id}")
            t |> equal("{r.expected}", "{[tb.eof]}", "{text} on {id}")
        }
    }
}

[test(description = "a grammar whose action or goto table passes 2147483647 cells is refused by the pinned core with the table's name and size, and one of just that many cells is not")]
def test_core_table_size(t : T?) {
    t |> equal(table_size_fault(47001, 1, 47001), "the goto table is too large: 47001 states by 47001 columns, at most 2147483647 cells")
    t |> equal(table_size_fault(47002, 47001, 2), "the action table is too large: 47002 states by 47001 columns, at most 2147483647 cells")
    t |> equal(table_size_fault(2147483647, 1, 1), "")
}

[test(description = "a program that gives itself a stack of 8192 bytes builds tables with build_lalr_core, in a process of its own: a grammar with conflicts and one without a terminal", timeout = 300)]
def test_core_in_a_small_stack(t : T?) {
    let run <- run_das("_core_small_stack.das")
    t |> equal(run.rc, 0, run.output)
    t |> success(find(run.output, "5 states, 1 conflicts\n2 states, 0 conflicts\n") >= 0, run.output)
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

[test(description = "build_lalr_core leaves no live heap, the pinned core's build under it included: after a warm-up 10 and then 20 calls leave nothing, on a grammar with conflicts, on one deriving no terminal string, on an undeclared root and on grammars without a terminal")]
def test_core_heap(t : T?) {
    for (text, root in ["S: S S; S: x", "S: S S; S: x S", "S: x", "S: ", "S: S", "S: S x; S: ", "S: ; D: x", "S: A; A: B; B: A"], [0, 0, 9, 0, 0, 0, 0, 0]) {
        let gb <- grammar(text)
        expect_heap_flat(t, "{text}, root {root}") {
            var inscope tb <- core_most(gb, root)
        }
    }
}

//! `S: S S; S: x; S: A y; A: x` whole against the same tables after `blk`: state 2 reduces by 2 on `x` and by 4 on `y`,
//! state 4 shifts to 2 or reduces by 1 on `x`
def private damage(raw : bool; blk : block<(var o : LalrTables) : void>) : TablesDiff {
    let gb <- grammar("S: S S; S: x; S: A y; A: x")
    let whole <- build_lalr(gb, 0)
    var other <- build_lalr(gb, 0)
    invoke(blk, other)
    return <- compare_tables(whole, other, raw)
}

//! the damage `blk` is a failure that starts with `want`, before precedence and after it
def private expect_difference(t : T?; want : string; blk : block<(var o : LalrTables) : void>) {
    for (raw in [true, false]) {
        let d <- damage(raw, blk)
        t |> success(starts_with(d.failure, want), "{want}, raw {raw}: {d.failure}")
        t |> equal(length(d.notes), 0, want)
    }
}

[test(description = "compare_tables names the first difference of two tables, before and after precedence: the refusal and its rule, a size, the policy, a symbol, a production, then by state and symbol an action, a second action too many or missing, a cell closed to the default, a goto, a consistent state, the kernel items' order, and last the states and the conflicts")]
def test_compare_names_the_difference(t : T?) {
    t |> expect_difference("the refusal: build_lalr has '' about rule '', the dasLR1 core has 'no' about rule ''") $(var o) { o.err = "no"; }
    t |> expect_difference("the refusal: build_lalr has '' about rule '', the dasLR1 core has '' about rule 'S'") $(var o) { o.err_rule = "S"; }
    t |> expect_difference("the sizes: ") $(var o) { o.root = 1; }
    t |> expect_difference("the sizes: ") $(var o) { o.default_reduction = DefaultReduction.accepting; }
    t |> expect_difference("terminal 1: build_lalr has y, the dasLR1 core has z") $(var o) { o.term_names[1] = "z"; }
    t |> expect_difference("rule 1: build_lalr has A, the dasLR1 core has B") $(var o) { o.rule_names[1] = "B"; }
    t |> expect_difference("production 3: ") $(var o) { o.prods[3].rhs[1] = 0; }
    t |> expect_difference("state 2 on x: build_lalr has reduce S ::= x, the dasLR1 core has reduce A ::= x") $(var o) { o.action[6] = -5; }
    t |> expect_difference("state 2 on y: build_lalr has reduce A ::= x, the dasLR1 core has reduce A ::= x | reduce S ::= x") $(var o) { o.alt[7] <- [-3]; }
    t |> expect_difference("state 4 on x: build_lalr has shift to 2 | reduce S ::= S S, the dasLR1 core has shift to 2") $(var o) { o.alt |> erase(12); }
    t |> expect_difference("state 4 on y, closed to the default: build_lalr has false, the dasLR1 core has true") $(var o) { o.no_default |> insert(13); }
    t |> expect_difference("state 4 after rule S: build_lalr has state 4, the dasLR1 core has state 5") $(var o) { o.goto_nt[12] = 5; }
    t |> expect_difference("state 5, its one production: build_lalr has 3, the dasLR1 core has -1") $(var o) { o.consistent[5] = -1; }
    t |> expect_difference("state 4, kernel items (production, dot): ") $(var o) { swap(o.kernels[4][0], o.kernels[4][1]); }
    t |> expect_difference("the counts: build_lalr has 6 states, 1 conflicts, the dasLR1 core has 5 states, 1 conflicts") $(var o) { o.nstates = 5; }
    t |> expect_difference("the counts: build_lalr has 6 states, 1 conflicts, the dasLR1 core has 6 states, 2 conflicts") $(var o) { o.conflicts = 2; }
    t |> expect_difference("state 1 after rule S: ") $(var o) {
        o.action[6] = -5
        o.goto_nt[3] = 5
    }
}

[test(description = "the order of a cell's actions and the wording of first_conflict are notes before precedence and failures after it; the default reductions, which follow that order, are compared after it alone")]
def test_compare_raw_and_resolved(t : T?) {
    let order = "state 4 on x: build_lalr has shift to 2 | reduce S ::= S S, the dasLR1 core has reduce S ::= S S | shift to 2"
    let words = "the first conflict: build_lalr has 'shift/reduce conflict in state 4 on x: reduce S ::= S S', the dasLR1 core has 'other'"
    for (raw in [true, false]) {
        let reordered <- damage(raw) $(var o) {
            o.action[12] = -2
            o.alt[12] <- [3]
        }
        t |> equal(reordered.failure, raw ? "" : order)
        t |> equal(join(reordered.notes, "\n"), raw ? "{order}; the same actions in another order" : "")
        let worded <- damage(raw) $(var o) { o.first_conflict = "other"; }
        t |> equal(worded.failure, raw ? "" : words)
        t |> equal(join(worded.notes, "\n"), raw ? words : "")
        let defred <- damage(raw) $(var o) { o.defred[2] = 4; }
        t |> equal(defred.failure, raw ? "" : "state 2, default reduction: build_lalr has 2, the dasLR1 core has 4")
        let defaulted <- damage(raw) $(var o) { o.defaulted[5] = false; }
        t |> equal(defaulted.failure, raw ? "" : "state 5, reduces unread: build_lalr has true, the dasLR1 core has false")
    }
}

[test(description = "compare_builders is clean on the two builders' tables and on a refusal both give, stops at a raw difference, and compares what precedence makes of them: two shifts of one cell in another order are the same raw actions and resolve apart")]
def test_compare_builders(t : T?) {
    let gb <- grammar("S: S S; S: x; S: A y; A: x")
    let today <- build_lalr(gb, 0)
    var core <- core_most(gb, 0)
    let clean <- compare_builders(today, core, gb)
    t |> equal("{clean.failure}{length(clean.notes)}", "0")
    var shifts <- build_lalr(gb, 0)
    var turned <- build_lalr(gb, 0)
    shifts.action[12] = 4
    shifts.alt[12] <- [3]
    turned.alt[12] <- [4]
    let apart <- compare_builders(shifts, turned, gb)
    t |> equal(length(apart.notes), 1)
    t |> equal(apart.failure, "after precedence, state 4 on x: build_lalr has shift to 2, the dasLR1 core has shift to 3")
    core.goto_nt[0] = 5
    t |> equal(compare_builders(today, core, gb).failure, "state 0 after rule S: build_lalr has state 1, the dasLR1 core has state 5")
    let refused <- grammar("S: S x")
    t |> equal(compare_builders(build_lalr(refused, 0), core_most(refused, 0), refused).failure, "")
}
