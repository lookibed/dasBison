options gen2
options indenting = 4
// live-heap tests run on the persistent heap: under dastest the default heap gives a freed block's
// bytes back to heap_bytes_allocated only when it is the block allocated last, so a grown array's old
// buffers, a rehashed table's and any block freed out of order stay counted
options persistent_heap = true

require dastest/testing_boost public
require bison/lalr
require bison/prec
require daslib/strings_boost
require _lalr_fixtures

def private tid(gb : LalrBuilder; name : string) : int => gb.term_index?[name] ?? -1

def private expr_grammar() : LalrBuilder {
    var gb : LalrBuilder
    prod(gb, "E", "E + T")
    prod(gb, "E", "T")
    prod(gb, "T", "T * F")
    prod(gb, "T", "F")
    prod(gb, "F", "( E )")
    prod(gb, "F", "id")
    return <- gb
}

[test(description = "the textbook expression grammar builds to its twelve LALR(1) states with no conflict and parses by precedence")]
def test_expression_grammar(t : T?) {
    let gb <- expr_grammar()
    let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
    t |> equal(tb.err, "")
    t |> equal(tb.nstates, 12)
    t |> equal(tb.conflicts, 0)
    t |> equal(length(tb.alt), 0)
    t |> equal(tb.nterms, 6)
    t |> equal(tb.term_names[tb.eof], "<end>")
    {
        for (s in ["id", "id + id * id", "( id + id ) * id", "( ( id ) )"]) {
            let r <- lr_parse(tb, tokens(gb, s))
            t |> success(r.ok, s)
        }
    }
    {
        let r <- lr_parse(tb, tokens(gb, "id + id * id"))
        let names <- [for (p in r.reductions); describe_prod(tb, p)]
        t |> equal(names[length(names) - 2], "T ::= T * F")
        t |> equal(names[length(names) - 1], "E ::= E + T")
    }
    {
        let r <- lr_parse(tb, tokens(gb, "id + * id"))
        t |> success(!r.ok)
        t |> equal(r.pos, 2)
        t |> equal(r.token, tid(gb, "*"))
        t |> equal(r.expected, [tid(gb, "("), tid(gb, "id")])
    }
    {
        let r <- lr_parse(tb, tokens(gb, "( id +"))
        t |> success(!r.ok)
        t |> equal(r.pos, 3)
        t |> equal(r.token, tb.eof)
        t |> equal(length(r.expected), 2)
    }
    {
        let r <- lr_parse(tb, tokens(gb, "id id"))
        t |> success(!r.ok)
        t |> equal(r.pos, 1)
        t |> equal(r.expected, [tid(gb, "+"), tid(gb, "*"), tb.eof])
    }
}

// LALR merges the states after `a c` and `b c`, so `E ::= c` reduces on both `x` and `y` there
def private merged_lookaheads() : LalrBuilder {
    var gb : LalrBuilder
    prod(gb, "S", "a E x")
    prod(gb, "S", "b E y")
    prod(gb, "E", "c")
    prod(gb, "E", "c z")
    return <- gb
}

[test(description = "the expected set is the one of the stack the refused token was read on: after a merged state reduces on the doomed token, a terminal the reduce made unreachable stays expected")]
def test_expected_before_reduce(t : T?) {
    let gb <- merged_lookaheads()
    let tb <- build_lalr(gb, gb.rule_index?["S"] ?? -1)
    t |> equal(tb.err, "")
    let r <- lr_parse(tb, tokens(gb, "a c y"))
    t |> success(!r.ok)
    t |> equal(r.pos, 2)
    t |> equal(r.token, tid(gb, "y"))
    t |> equal(describe_prod(tb, r.reductions[0]), "E ::= c")
    t |> equal(r.expected, [tid(gb, "x"), tid(gb, "z")])
}

[test(description = "the dangling else keeps exactly one shift/reduce cell, both actions in it, and the primary shift binds else to the inner if")]
def test_dangling_else(t : T?) {
    let gb <- dangling_else()
    let tb <- build_lalr(gb, gb.rule_index?["S"] ?? -1)
    t |> equal(tb.err, "")
    t |> equal(tb.conflicts, 1)
    t |> equal(length(tb.alt), 1)
    let lines <- describe_conflicts(tb)
    t |> equal(length(lines), 1)
    t |> success(find(lines[0], "on else: shift to") >= 0, lines[0])
    t |> success(find(lines[0], "| reduce S ::= if C then S") >= 0, lines[0])
    t |> success(starts_with(tb.first_conflict, "shift/reduce conflict in state"),
                 tb.first_conflict)
    for (cell, extra in keys(tb.alt), values(tb.alt)) {
        t |> equal(cell % tb.nterms, tid(gb, "else"))
        t |> success(tb.action[cell] > 0, "the shift stays primary")
        t |> equal(length(extra), 1)
        t |> success(extra[0] < 0, "the reduce is kept in alt")
    }
    let r <- lr_parse(tb, tokens(gb, "if cond then if cond then other else other"))
    t |> success(r.ok)
    let ifs <- [for (p in r.reductions); describe_prod(tb, p);
                where tb.prods[p].lhs == (gb.rule_index?["S"] ?? -1) && length(tb.prods[p].rhs) > 1]
    t |> equal(ifs, ["S ::= if C then S else S", "S ::= if C then S"])
}

[test(description = "two rules deriving the same terminal keep a reduce/reduce cell with both reductions")]
def test_reduce_reduce(t : T?) {
    var gb : LalrBuilder
    prod(gb, "S", "A")
    prod(gb, "S", "B")
    prod(gb, "A", "x")
    prod(gb, "B", "x")
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    t |> equal(tb.conflicts, 1)
    t |> success(starts_with(tb.first_conflict, "reduce/reduce conflict"), tb.first_conflict)
    let lines <- describe_conflicts(tb)
    t |> success(find(lines[0], "on <end>: reduce A ::= x | reduce B ::= x") >= 0, lines[0])
}

[test(description = "a reachable rule that derives no terminal string, or has no production, fails the build naming the rule, an unreachable one does not; an undeclared symbol, root or left-hand side fails it too")]
def test_ill_formed(t : T?) {
    {
        var gb : LalrBuilder
        prod(gb, "S", "A x")
        prod(gb, "A", "A y")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.err, "rule 'A' derives no terminal string")
        t |> equal(tb.err_rule, "A")
        t |> equal(tb.nstates, 0)
        t |> success(!lr_parse(tb, tokens(gb, "x")).ok)
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "x")
        prod(gb, "S", "Empty")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.err, "rule 'Empty' derives no terminal string")
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "x")
        prod(gb, "Dead", "Dead y")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.err, "")
        t |> success(lr_parse(tb, tokens(gb, "x")).ok)
    }
    {
        var gb : LalrBuilder
        declare_terms(gb, 2)
        add_production(gb, rule_id(gb, "S"), [term_sym(0), term_sym(2)])
        let tb <- build_lalr(gb, 0)
        t |> equal(tb.err, "production 0 of 'S' uses terminal 2, which is not declared")
        var gb2 : LalrBuilder
        add_production(gb2, rule_id(gb2, "S"), [rule_sym(5)])
        t |> equal(build_lalr(gb2, 0).err, "production 0 of 'S' uses rule 5, which is not declared")
        t |> equal(build_lalr(gb2, 3).err, "root rule 3 is not a declared rule")
        t |> equal(build_lalr(gb2, -1).err, "root rule -1 is not a declared rule")
        var gb3 : LalrBuilder
        rule_id(gb3, "S")
        add_production(gb3, 4, [term_sym(term_id(gb3, "x"))])
        t |> equal(build_lalr(gb3, 0).err, "production 0 has left-hand side 4, not a declared rule")
    }
}

[test(description = "an epsilon production builds and parses the empty and non-empty sentence")]
def test_epsilon(t : T?) {
    var gb : LalrBuilder
    prod(gb, "L", "")
    prod(gb, "L", "L item")
    let tb <- build_lalr(gb, rule_id(gb, "L"))
    t |> equal(tb.err, "")
    t |> equal(tb.conflicts, 0)
    t |> success(lr_parse(tb, tokens(gb, "")).ok)
    t |> success(lr_parse(tb, tokens(gb, "item item item")).ok)
    let bad <- lr_parse(tb, [-1])
    t |> success(!bad.ok, "a negative token id is refused")
}

[test(description = "lookaheads 951 and 2999 of one item keep apart over 3000 terminals, and a 4096-terminal production ending in a rule parses: the item key packs no field of fixed width")]
def test_wide_grammar(t : T?) {
    {
        var gb : LalrBuilder
        declare_terms(gb, 3000)
        let s = rule_id(gb, "S")
        let a = rule_id(gb, "A")
        add_production(gb, s, [rule_sym(a), term_sym(951)])
        add_production(gb, s, [rule_sym(a), term_sym(2999)])
        add_production(gb, a, [term_sym(10)])
        add_production(gb, a, [term_sym(10), term_sym(11)])
        let tb <- build_lalr(gb, s)
        t |> equal(tb.err, "")
        t |> equal(tb.conflicts, 0)
        t |> equal(tb.nterms, 3001)
        for (k in [951, 2999]) {
            t |> success(lr_parse(tb, [10, k]).ok, "A ::= 10, then {k}")
            t |> success(lr_parse(tb, [10, 11, k]).ok, "A ::= 10 11, then {k}")
        }
        let r <- lr_parse(tb, [10, 1500])
        t |> success(!r.ok)
        t |> equal(r.expected, [11, 951, 2999])
    }
    {
        var gb : LalrBuilder
        declare_terms(gb, 2)
        let s = rule_id(gb, "S")
        let b = rule_id(gb, "B")
        var long_rhs <- [for (_ in range(4096)); term_sym(0)]
        long_rhs |> push(rule_sym(b))
        add_production(gb, s, long_rhs)
        add_production(gb, b, [term_sym(1)])
        let tb <- build_lalr(gb, s)
        t |> equal(tb.err, "")
        var input <- [for (_ in range(4096)); 0]
        input |> push(1)
        let r <- lr_parse(tb, input)
        t |> success(r.ok, r.err)
    }
}

[test(description = "a nullable rule lets FIRST and the lookaheads see past it, and FIRST reaches a rule through a chain declared after its user: S ::= A B c with B nullable takes a c, S ::= A C with C ::= B ::= y takes x y")]
def test_nullable_first(t : T?) {
    {
        var gb : LalrBuilder
        prod(gb, "S", "A B c")
        prod(gb, "A", "a")
        prod(gb, "B", "")
        prod(gb, "B", "b")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.err, "")
        t |> equal(tb.conflicts, 0)
        t |> success(lr_parse(tb, tokens(gb, "a c")).ok, "a c")
        t |> success(lr_parse(tb, tokens(gb, "a b c")).ok, "a b c")
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "A C")
        prod(gb, "C", "B")
        prod(gb, "B", "y")
        prod(gb, "A", "x")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.err, "")
        t |> success(lr_parse(tb, tokens(gb, "x y")).ok, "x y")
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "A D")
        prod(gb, "D", "C")
        prod(gb, "C", "B")
        prod(gb, "B", "y")
        prod(gb, "A", "x")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> success(lr_parse(tb, tokens(gb, "x y")).ok,
                     "x y through D ::= C ::= B, each declared after its user")
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "A D")
        prod(gb, "D", "B c")
        prod(gb, "A", "a")
        prod(gb, "B", "")
        prod(gb, "B", "b")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> success(lr_parse(tb, tokens(gb, "a c")).ok, "FIRST(D) passes the nullable B")
    }
}

[test(description = "an action two closure items add to one cell is one action: S ::= x E y | x E y w with E ::= ε has no conflict, and a cell of three reductions each added twice keeps two in alt, and the first conflict names the first cell's first other action")]
def test_duplicate_actions(t : T?) {
    {
        var gb : LalrBuilder
        prod(gb, "S", "x E y")
        prod(gb, "S", "x E y w")
        prod(gb, "E", "")
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.conflicts, 0)
        t |> equal(length(tb.alt), 0)
        t |> success(lr_parse(tb, tokens(gb, "x y w")).ok)
    }
    var gb : LalrBuilder
    for (r in ["E", "F", "G"]) {
        prod(gb, "S", "x {r} y")
        prod(gb, "S", "x {r} y w")
        prod(gb, r, "")
    }
    prod(gb, "S", "z H q")
    prod(gb, "S", "z K q")
    prod(gb, "H", "")
    prod(gb, "K", "")
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    t |> equal(tb.conflicts, 2)
    let lines <- describe_conflicts(tb)
    t |> equal(length(lines), 2)
    t |> success(ends_with(lines[0], " on y: reduce E ::= | reduce F ::= | reduce G ::="), lines[0])
    t |> success(ends_with(lines[1], " on q: reduce H ::= | reduce K ::="), lines[1])
    t |> success(ends_with(tb.first_conflict, " on y: reduce F ::="), tb.first_conflict)
}

[test(description = "lr_parse stops a cycle of primary reduces - the default keeps A ::= B, the earlier production, on the end of input - at the cap and refuses the end of input it reads there with no expected terminal, as the [bison] driver does; and refuses the end-of-input id inside the token array as an unknown terminal")]
def test_parse_edges(t : T?) {
    {
        var gb : LalrBuilder
        prod(gb, "A", "B")
        prod(gb, "S", "B")
        prod(gb, "B", "A")
        prod(gb, "B", "x")
        let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "S")), gb)
        t |> equal(res.report.reduce_reduce, 1)
        let r <- lr_parse(res.tables, tokens(gb, "x"))
        t |> success(!r.ok)
        t |> success(starts_with(r.err, "reduce loop in state "), r.err)
        t |> equal(length(r.reductions), LR_MAX_REDUCES)
        t |> equal(r.pos, 1)
        t |> equal(r.token, res.tables.eof)
        t |> equal(r.expected, array<int>())
    }
    let gb <- expr_grammar()
    let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
    let r <- lr_parse(tb, [tid(gb, "id"), tb.eof, tid(gb, "+"), tid(gb, "id")])
    t |> success(!r.ok)
    t |> equal(r.pos, 1)
    t |> equal(r.token, tb.eof)
}

// `P ::= P St | St`, `St ::= x ;`: every state after a `;` reduces by one production alone
def private statements() : LalrBuilder {
    var gb : LalrBuilder
    prod(gb, "P", "P St")
    prod(gb, "P", "St")
    prod(gb, "St", "x ;")
    return <- gb
}

// `tb` with its default reductions set again under `policy`
def private under(tb : LalrTables; policy : DefaultReduction) : LalrTables {
    var c := tb
    set_default_reductions(c, policy)
    return <- c
}

// each state's default reduction as `production` or `production, read` (a defaulted state), sorted
def private defaults_of(tb : LalrTables) : array<string> {
    var out <- [for (s in range(tb.nstates)); "{describe_prod(tb, tb.defred[s])}{tb.defaulted[s] ? ", no read" : ""}";
                where tb.defred[s] >= 0]
    sort(out)
    return <- out
}

[test(description = "defred per state under each lr.default-reduction value: most defaults every consistent state and the most frequent reduce of the expression grammar's E ::= T . and E ::= E + T . states, consistent only the four one-reduce states, accepting none; only a state whose whole row is its default reads no token")]
def test_default_reductions(t : T?) {
    let gb <- expr_grammar()
    let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
    t |> equal(tb.default_reduction, DefaultReduction.most)
    let consistent <- ["F ::= ( E ), no read", "F ::= id, no read", "T ::= F, no read", "T ::= T * F, no read"]
    var most <- ["E ::= E + T", "E ::= T"]
    most |> push_from(consistent)
    sort(most)
    t |> equal(defaults_of(tb), most)
    t |> equal(defaults_of(under(tb, DefaultReduction.consistent)), consistent)
    t |> equal(length(defaults_of(under(tb, DefaultReduction.accepting))), 0)
    var sg <- statements()
    let st <- build_lalr(sg, rule_id(sg, "P"))
    let all <- ["P ::= P St, no read", "P ::= St, no read", "St ::= x ;, no read"]
    t |> equal(defaults_of(st), all)
    t |> equal(defaults_of(under(st, DefaultReduction.consistent)), all)
    t |> equal(length(defaults_of(under(st, DefaultReduction.accepting))), 0)
    for (s in range(st.nstates)) {
        let accepts = st.action[s * st.nterms + st.eof] == LALR_ACCEPT
        t |> success(!accepts || st.defred[s] < 0, "the accepting state {s} reads the end of input")
    }
}

[test(description = "with consistent or most a reduce after a complete statement runs when the lexer has given N tokens, with accepting at N + 1; the end of input is read once, after which the parser accepts")]
def test_reads_before_reduce(t : T?) {
    var gb <- statements()
    let tb <- build_lalr(gb, rule_id(gb, "P"))
    let input <- tokens(gb, "x ; x ;")
    for (policy, reads in [DefaultReduction.most, DefaultReduction.consistent, DefaultReduction.accepting],
            [[2, 2, 4, 4], [2, 2, 4, 4], [3, 3, 5, 5]]) {
        let r <- lr_parse(under(tb, policy), input)
        t |> success(r.ok, "{policy}")
        t |> equal(r.reads, reads, "{policy}")
        t |> equal(r.read, length(input) + 1, "{policy}: the end of input read once")
    }
    var one : LalrBuilder
    prod(one, "S", "a")
    let ot <- build_lalr(one, rule_id(one, "S"))
    for (policy, reads in [DefaultReduction.most, DefaultReduction.accepting], [[1], [2]]) {
        let r <- lr_parse(under(ot, policy), tokens(one, "a"))
        t |> success(r.ok, "{policy}")
        t |> equal(r.reads, reads, "{policy}")
        t |> equal(r.read, 2, "{policy}: accepted on the end of input, nothing read after it")
    }
}

[test(description = "under most a syntax error is found after the extra default reduces, never after a shift: id id is refused at the same token with the same expected set under every value, after 0, 2 and 3 reductions, in a state with no default reduction")]
def test_error_after_default_reduces(t : T?) {
    let gb <- expr_grammar()
    let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
    let input <- tokens(gb, "id id")
    for (policy, done in [DefaultReduction.accepting, DefaultReduction.consistent, DefaultReduction.most],
            [array<string>(), ["F ::= id", "T ::= F"], ["F ::= id", "T ::= F", "E ::= T"]]) {
        let pt <- under(tb, policy)
        let r <- lr_parse(pt, input)
        t |> success(!r.ok, "{policy}")
        t |> equal(r.pos, 1, "{policy}")
        t |> equal(r.token, tid(gb, "id"), "{policy}")
        t |> equal(r.expected, [tid(gb, "+"), tid(gb, "*"), tb.eof], "{policy}")
        t |> equal([for (p in r.reductions); describe_prod(pt, p)], done, "{policy}")
        t |> equal(pt.defred[r.state], -1, "{policy}: refused where no default applies")
    }
}

// `sentences` under most and consistent against accepting: an accepted one reduces the same
// productions in the same order, a refused one stops at the same token with the same expected set
def private same_trees(t : T?; gb : LalrBuilder; tb : LalrTables; sentences : array<string>) {
    let old <- under(tb, DefaultReduction.accepting)
    for (s in sentences) {
        let want <- lr_parse(old, tokens(gb, s))
        for (policy in [DefaultReduction.most, DefaultReduction.consistent]) {
            let r <- lr_parse(under(tb, policy), tokens(gb, s))
            t |> equal(r.ok, want.ok, "{policy}: {s}")
            if (want.ok) {
                t |> equal(r.reductions, want.reductions, "{policy}: {s}")
            }
            t |> equal(r.pos, want.pos, "{policy}: {s}")
            t |> equal(r.token, want.token, "{policy}: {s}")
            t |> equal(r.expected, want.expected, "{policy}: {s}")
        }
    }
}

[test(description = "every fixture grammar of these tests reduces an accepted sentence by the same productions in the same order under most, consistent and accepting - accepting being the driver that reads before every action - and refuses a bad one at the same token with the same expected set")]
def test_same_trees(t : T?) {
    {
        let gb <- expr_grammar()
        let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
        same_trees(t, gb, tb, ["id", "id + id * id", "( id + id ) * id", "( ( id ) )", "id + * id", "( id +", "id id"])
    }
    {
        var gb <- merged_lookaheads()
        same_trees(t, gb, build_lalr(gb, rule_id(gb, "S")), ["a c x", "b c y", "a c z x", "a c y", "b c z"])
    }
    {
        var gb <- dangling_else()
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        same_trees(t, gb, tb, ["if cond then if cond then other else other", "other", "if cond then other else", "else"])
    }
    {
        var gb : LalrBuilder
        prod(gb, "L", "")
        prod(gb, "L", "L item")
        same_trees(t, gb, build_lalr(gb, rule_id(gb, "L")), ["", "item item item"])
    }
    {
        var gb : LalrBuilder
        prod(gb, "S", "A B c")
        prod(gb, "A", "a")
        prod(gb, "B", "")
        prod(gb, "B", "b")
        same_trees(t, gb, build_lalr(gb, rule_id(gb, "S")), ["a c", "a b c", "a b", "c"])
    }
    {
        var gb <- statements()
        same_trees(t, gb, build_lalr(gb, rule_id(gb, "P")), ["x ;", "x ; x ; x ;", "x ; ;", "x x"])
    }
}

[test(description = "whether a reduce runs before the next read depends on the path, not the state: in S ::= t X, X ::= n | n l r on t n, X ::= n reduces in a state that shifts l, so the end of input is already read when the defaulted S ::= t X . reduces - the reads are the same under most and accepting")]
def test_read_held_by_path(t : T?) {
    var gb : LalrBuilder
    prod(gb, "S", "t X")
    prod(gb, "X", "n")
    prod(gb, "X", "n l r")
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    let after_t = tb.action[tid(gb, "t")] - 1
    let after_x = tb.goto_nt[after_t * tb.nrules + rule_id(gb, "X")]
    t |> success(tb.defaulted[after_x], "S ::= t X . is defaulted under most")
    let input <- tokens(gb, "t n")
    for (policy in [DefaultReduction.most, DefaultReduction.accepting]) {
        let pt <- under(tb, policy)
        let r <- lr_parse(pt, input)
        t |> success(r.ok, "{policy}")
        t |> equal([for (p in r.reductions); describe_prod(pt, p)], ["X ::= n", "S ::= t X"], "{policy}")
        t |> equal(r.reads, [3, 3], "{policy}")
    }
}

[test(description = "most breaks a tie of reduce counts by the lowest production: in S ::= A x | B y, A ::= a, B ::= a the state after a defaults to A ::= a on the end of input, which reduces before the end of input is refused")]
def test_most_tie_lowest_production(t : T?) {
    var gb : LalrBuilder
    prod(gb, "S", "A x")
    prod(gb, "S", "B y")
    prod(gb, "A", "a")
    prod(gb, "B", "a")
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    let after_a = tb.action[tid(gb, "a")] - 1
    t |> equal(describe_prod(tb, tb.defred[after_a]), "A ::= a")
    t |> success(!tb.defaulted[after_a], "x and y take different reduces")
    let r <- lr_parse(tb, tokens(gb, "a"))
    t |> success(!r.ok)
    t |> equal([for (p in r.reductions); describe_prod(tb, p)], ["A ::= a"])
    t |> equal(r.pos, 1)
    t |> equal(r.token, tb.eof)
    t |> equal(r.expected, [tid(gb, "x"), tid(gb, "y")])
}

[test(description = "state_items: a state's kernel items as (production, dot) and in words - the start state, the accepting state with two kernel items, a state with two, a state after an opening parenthesis - and not their closure")]
def test_state_items(t : T?) {
    let gb <- expr_grammar()
    let tb <- build_lalr(gb, gb.rule_index?["E"] ?? -1)
    t |> equal(state_items(tb, 0), [int2(0, 0)])
    t |> equal(state_items(tb, 1), [int2(0, 1), int2(1, 1)])
    t |> equal(tb.action[1 * tb.nterms + tb.eof], LALR_ACCEPT)
    let words <- [for (s in [0, 1, 2, 4]); join([for (it in state_items(tb, s)); describe_item(tb, it)], "; ")]
    t |> equal(words[0], "<start> ::= . E")
    t |> equal(words[1], "<start> ::= E .; E ::= E . + T")
    t |> equal(words[2], "E ::= T .; T ::= T . * F")
    t |> equal(words[3], "F ::= ( . E )")
    t |> equal(length(tb.kernels), tb.nstates)
}

//! the stack after `term` is taken from `stack`: its reduce chain, then the shift; empty when the
//! term is refused or accepted
def private stack_after(tb : LalrTables; lhs, len : array<int>; stack : array<int>; term : int) : array<int> {
    var out := stack
    for (_ in range(100)) {
        let a = tb.action[out[length(out) - 1] * tb.nterms + term]
        if (is_shift(a)) {
            out |> push(a - 1)
            return <- out
        }
        break if (a >= 0)
        let p = reduce_prod(a)
        let depth = length(out) - len[p]
        let to = tb.goto_nt[out[depth - 1] * tb.nrules + lhs[p]]
        break if (to < 0)
        out |> resize(depth + 1)
        out[depth] = to
    }
    var none : array<int>
    return <- none
}

[test(description = "lr_takes_at_read answers lr_takes on the read-time stack laid out as states below low and saved above it, at every split of every stack the shifts of five grammars reach, for every terminal, over one probe array kept across calls")]
def test_takes_at_read_is_lr_takes(t : T?) {
    var inscope grammars : array<tuple<gb : LalrBuilder; root : string>>
    grammars |> emplace((gb <- expr_grammar(), root = "E"))
    grammars |> emplace((gb <- merged_lookaheads(), root = "S"))
    grammars |> emplace((gb <- statements(), root = "P"))
    grammars |> emplace((gb <- dangling_else(), root = "S"))
    var eps : LalrBuilder
    prod(eps, "L", "")
    prod(eps, "L", "L item")
    prod(eps, "L", "L ( L )")
    grammars |> emplace((gb <- eps, root = "L"))
    var probe : array<int>
    var checks = 0
    for (g in grammars) {
        let tb <- build_lalr(g.gb, g.gb.rule_index?[g.root] ?? -1)
        let cols <- prod_columns(tb)
        var inscope todo : array<array<int>>
        todo |> emplace([0])
        var seen = 0
        while (!empty(todo) && seen < 400) {
            var inscope stack <- todo[length(todo) - 1]
            todo |> pop()
            seen++
            for (k in range(1, length(stack) + 1)) {
                var inscope states := stack
                states |> resize(k)
                var inscope saved <- [for (i in range(length(stack) - k)); stack[length(stack) - 1 - i]]
                for (term in range(tb.nterms)) {
                    let want = lr_takes(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules, stack, term)
                    let got = lr_takes_at_read(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules,
                                               states, k, saved, length(saved), probe, term)
                    t |> equal(got, want, "{g.root} {stack} split {k} term {term}")
                    checks++
                }
            }
            continue if (length(stack) > 6)
            for (term in range(tb.nterms)) {
                var inscope next <- stack_after(tb, cols.lhs, cols.len, stack, term)
                todo |> emplace(next) if (!empty(next))
            }
        }
    }
    t |> success(checks > 1000, "{checks} checks")
}

//! the live heap bytes `n` builds of `S ::= x` leave, every result held in an `inscope` local
def private build_bytes(n : int) : uint64 {
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var inscope gb : LalrBuilder
        prod(gb, "S", "x")
        var inscope t <- build_lalr(gb, rule_id(gb, "S"))
        var inscope r <- resolve_precedence(t, gb)
        var inscope cs <- describe_conflicts(r.tables)
    }
    return heap_bytes_allocated() - before
}

//! the live heap bytes `n` runs of `lr_parse` over `text` leave, every result held in an `inscope` local
def private parse_bytes(t : LalrTables; gb : LalrBuilder; text : string; n : int) : uint64 {
    var inscope toks <- tokens(gb, text)
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var inscope r <- lr_parse(t, toks)
    }
    return heap_bytes_allocated() - before
}

[test(description = "the builder and the reference driver free their working storage: after a warm-up, the live heap after 20 builds of S ::= x (with precedence resolution and the conflict list) is the live heap after 10, and so is the heap after 20 lr_parse runs - an accepted and a refused one, with default reductions and with every reduce reading its lookahead (which keeps the read-time states) - against 10, every returned object held in an inscope local")]
def test_builder_and_driver_heap_flat(t : T?) {
    build_bytes(3)
    let b10 = build_bytes(10)
    t |> equal(build_bytes(20), b10)
    t |> equal(b10, 0ul)
    var inscope gb : LalrBuilder
    prod(gb, "S", "x")
    for (policy in [DefaultReduction.most, DefaultReduction.accepting]) {
        var inscope tables <- build_lalr(gb, rule_id(gb, "S"), policy)
        for (text in ["x", "x x"]) {
            parse_bytes(tables, gb, text, 3)
            let p10 = parse_bytes(tables, gb, text, 10)
            t |> equal(parse_bytes(tables, gb, text, 20), p10, text)
            t |> equal(p10, 0ul, text)
        }
    }
}

[test(description = "the builder functions of lalr free what they do not return, on the success path and on each error path: after a warm-up, 10 and then 20 calls leave the live heap where it was - the builder calls, build_lalr on a good grammar, an undeclared rule, an empty grammar, a rule deriving no terminal string and a grammar with conflicts, the describe_* family and set_default_reductions")]
def test_lalr_builder_heap_flat(t : T?) {
    var inscope good : LalrBuilder
    prod(good, "S", "S S")
    prod(good, "S", "x")
    var inscope tb <- build_lalr(good, rule_id(good, "S"))
    let x = tid(good, "x")
    expect_heap_flat(t, "builder calls") {
        var inscope gb : LalrBuilder
        declare_terms(gb, 3)
        let s = rule_id(gb, "S")
        let tx = term_id(gb, "x")
        var inscope rhs <- [term_sym(tx), rule_sym(s)]
        add_production(gb, s, rhs)
        var inscope names : array<string>
        var inscope index : table<string; int>
        intern(names, index, "a")
    }
    for (kind in range(5)) {
        expect_heap_flat(t, "build_lalr kind {kind}") {
            var inscope gb : LalrBuilder
            if (kind == 0) {
                prod(gb, "S", "x")
            } elif (kind == 1) {
                prod(gb, "S", "U")
            } elif (kind == 2) {
                rule_id(gb, "S")
            } elif (kind == 3) {
                prod(gb, "S", "S x")
            } else {
                prod(gb, "S", "S S")
                prod(gb, "S", "x")
            }
            var inscope r <- build_lalr(gb, rule_id(gb, "S"), DefaultReduction.accepting)
        }
    }
    expect_heap_flat(t, "describe_*") {
        let a = describe_prod(tb, 1)
        var inscope items <- state_items(tb, 1)
        let b = describe_item(tb, items[0])
        let c = describe_action(tb, tb.action[x])
        var inscope cs <- describe_conflicts(tb)
    }
    expect_heap_flat(t, "set_default_reductions") {
        var inscope copy := tb
        set_default_reductions(copy, DefaultReduction.consistent)
    }
}

[test(description = "the driver functions of lalr free what they do not return: after a warm-up, 10 and then 20 calls leave the live heap where it was - lr_action, lr_no_read_action, the lr_takes family, prod_columns, lr_expected, lr_keep_popped, lr_stack_at_read, the scalar helpers, and lr_parse accepting, refusing and over tables with err set")]
def test_lalr_driver_heap_flat(t : T?) {
    var inscope good : LalrBuilder
    prod(good, "S", "S S")
    prod(good, "S", "x")
    var inscope tb <- build_lalr(good, rule_id(good, "S"))
    var inscope bad : LalrBuilder
    prod(bad, "S", "U x")
    rule_id(bad, "U")
    var inscope bad_t <- build_lalr(bad, rule_id(bad, "S"))
    t |> success(!empty(bad_t.err))
    var inscope cols <- prod_columns(tb)
    var inscope stack <- [0]
    var inscope toks <- tokens(good, "x x x")
    var inscope refused <- tokens(good, "")
    let x = tid(good, "x")
    expect_heap_flat(t, "lr_action, lr_no_read_action") {
        let a = lr_action(tb.action, tb.defred, tb.no_default, tb.nterms, 0, x)
        let b = lr_no_read_action(tb.defaulted, tb.defred, 0, false, 0)
    }
    expect_heap_flat(t, "lr_takes family") {
        let a = lr_takes(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules, stack, x)
        var inscope probe <- [0]
        let b = lr_takes_on(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules, probe, x)
        let c = lr_takes_at_read(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules, stack, 1, stack, 0, probe, x)
    }
    expect_heap_flat(t, "prod_columns, lr_expected") {
        var inscope pc <- prod_columns(tb)
        var inscope e <- lr_expected(tb.action, tb.goto_nt, cols.lhs, cols.len, tb.nterms, tb.nrules, stack)
    }
    expect_heap_flat(t, "lr_keep_popped, lr_stack_at_read") {
        var inscope deep <- [0, 1, 2]
        var inscope saved : array<int>
        var low = 3
        lr_keep_popped(deep, low, saved, 1)
        var inscope at <- lr_stack_at_read(deep, low, saved)
    }
    for (accepted in [true, false]) {
        expect_heap_flat(t, "lr_parse") {
            var inscope r <- lr_parse(tb, accepted ? toks : refused)
        }
    }
    expect_heap_flat(t, "scalar helpers") {
        let a = is_shift(1) && sym_is_rule(rule_sym(0)) && sym_rule_of(-1) == 0
        let b = reduce_action(1) + reduce_prod(-2) + term_sym(1)
    }
    expect_heap_flat(t, "lr_parse err tables") {
        var inscope r <- lr_parse(bad_t, toks)
    }
}
