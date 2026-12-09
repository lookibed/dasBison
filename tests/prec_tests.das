options gen2
options indenting = 4
// live-heap tests run on the persistent heap: under dastest the default heap gives a freed block's
// bytes back to heap_bytes_allocated only when it is the block allocated last, so a grown array's old
// buffers, a rehashed table's and any block freed out of order stay counted
options persistent_heap = true

require dastest/testing_boost public
require bison/lalr
require bison/prec
require bison/grammar_text
require daslib/strings_boost
require _lalr_fixtures

def private terms(var gb : LalrBuilder; names : array<string>) : array<int> =>
    <- [for (n in names); term_id(gb, n)]

// `E ::= E op E` per operator, `( E )` and `num`
def private arith(ops : array<string>) : LalrBuilder {
    var gb : LalrBuilder
    for (op in ops) {
        prod(gb, "E", "E {op} E")
    }
    prod(gb, "E", "( E )")
    prod(gb, "E", "num")
    return <- gb
}

def private expand(tb : LalrTables; words : array<string>; reductions : array<int>; var ri : int&;
                   var wi : int&) : string {
    ri--
    let rhs & = unsafe(tb.prods[reductions[ri]].rhs)
    var parts : array<string>
    parts |> resize(length(rhs))
    for (k in range(length(rhs))) {
        let i = length(rhs) - 1 - k
        if (rhs[i] < 0) {
            parts[i] = expand(tb, words, reductions, ri, wi)
        } else {
            wi--
            parts[i] = words[wi]
        }
    }
    if (length(parts) == 1) {
        return parts[0]
    } elif (length(parts) == 2) {
        return "{parts[0]}{parts[1]}"
    } elif (parts[0] == "(") {
        return parts[1]
    }
    return "{parts[1]}({parts[0]}, {parts[2]})"
}

// the parse of `text` in prefix form, read from `lr_parse`'s reductions backwards as a rightmost
// derivation; "error" when the parse fails
def private parse_tree(tb : LalrTables; gb : LalrBuilder; text : string) : string {
    let r <- lr_parse(tb, tokens(gb, text))
    return "error" if (!r.ok)
    let words <- [for (w in split(text, " ")); w; where !empty(w)]
    var ri = length(r.reductions)
    var wi = length(words)
    return expand(tb, words, r.reductions, ri, wi)
}

// every action of a resolved cell is accounted for: the chosen one (unless an error), the removed
// ones and the default's kept losers are, together, the actions the input cell held
def private check_accounted(t : T?; tb : LalrTables; res : PrecResult) {
    for (c in res.report.cells) {
        let cell = c.state * tb.nterms + c.term
        var inscope had <- [tb.action[cell]]
        tb.alt |> get(cell) $(extra) {
            had |> push_from(extra)
        }
        sort(had)
        var inscope got <- [for (a in c.removed); a]
        got |> push_from(c.kept)
        if (c.how != PrecHow.nonassoc) {
            got |> push(c.chosen)
        }
        sort(got)
        t |> equal(got, had, "state {c.state} on {c.token}")
        if (c.how == PrecHow.by_default) {
            t |> equal(length(c.removed), 0, "a default cell removes nothing")
        } else {
            t |> equal(length(c.kept), 0, "a resolved cell keeps nothing")
        }
    }
}

[test(description = "%left on + and * resolves the four shift/reduce cells of the ambiguous expression grammar into a copy: * binds tighter, + associates left")]
def test_left(t : T?) {
    var gb <- arith(["+", "*"])
    let e = rule_id(gb, "E")
    let tb <- build_lalr(gb, e)
    t |> equal(tb.conflicts, 4)
    prec_left(gb, terms(gb, ["+"]))
    prec_left(gb, terms(gb, ["*"]))
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_precedence, 4)
    t |> equal(res.report.by_default, 0)
    t |> equal(res.report.nonassoc_errors, 0)
    t |> equal(length(res.report.cells), 4)
    t |> equal(res.tables.conflicts, 0)
    t |> equal(length(res.tables.alt), 0)
    t |> equal(res.tables.first_conflict, "")
    t |> equal(format_report(res.report), "")
    t |> equal(tb.conflicts, 4)
    t |> equal(length(tb.alt), 4)
    check_accounted(t, tb, res)
    t |> equal(parse_tree(res.tables, gb, "1 + 2 * 3"), "+(1, *(2, 3))")
    t |> equal(parse_tree(res.tables, gb, "1 * 2 + 3"), "+(*(1, 2), 3)")
    t |> equal(parse_tree(res.tables, gb, "1 + 2 + 3"), "+(+(1, 2), 3)")
    t |> equal(parse_tree(res.tables, gb, "( 1 + 2 ) * 3"), "*(+(1, 2), 3)")
    t |> equal(parse_tree(tb, gb, "1 * 2 + 3"), "*(1, +(2, 3))")
    {
        var gb2 <- arith(["+", "*"])
        prec_left(gb2, terms(gb2, ["*"]))
        prec_left(gb2, terms(gb2, ["+"]))
        let res2 <- resolve_precedence(build_lalr(gb2, e), gb2)
        t |> equal(parse_tree(res2.tables, gb2, "1 + 2 * 3"), "*(+(1, 2), 3)")
    }
}

[test(description = "one %left level shared by + and - makes 1 - 2 - 3 and 1 - 2 + 3 reduce left to right")]
def test_left_same_level(t : T?) {
    var gb <- arith(["+", "-", "*"])
    prec_left(gb, terms(gb, ["+", "-"]))
    prec_left(gb, terms(gb, ["*"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"))
    t |> equal(tb.conflicts, 9)
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_precedence, 9)
    t |> equal(res.tables.conflicts, 0)
    t |> equal(parse_tree(res.tables, gb, "1 - 2 - 3"), "-(-(1, 2), 3)")
    t |> equal(parse_tree(res.tables, gb, "1 - 2 + 3"), "+(-(1, 2), 3)")
    t |> equal(parse_tree(res.tables, gb, "1 - 2 * 3 - 4"), "-(-(1, *(2, 3)), 4)")
    let r <- lr_parse(res.tables, tokens(gb, "1 - 2 - 3"))
    let ops <- [for (p in r.reductions); describe_prod(res.tables, p);
                where length(res.tables.prods[p].rhs) == 3]
    t |> equal(ops, ["E ::= E - E", "E ::= E - E"])
    t |> equal(r.reductions[2], 2)
}

[test(description = "%right makes 2 ^ 3 ^ 4 group to the right and still binds tighter than a lower %left")]
def test_right(t : T?) {
    var gb <- arith(["+", "^"])
    prec_left(gb, terms(gb, ["+"]))
    prec_right(gb, terms(gb, ["^"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"))
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_precedence, 4)
    t |> equal(res.tables.conflicts, 0)
    check_accounted(t, tb, res)
    t |> equal(parse_tree(res.tables, gb, "2 ^ 3 ^ 4"), "^(2, ^(3, 4))")
    t |> equal(parse_tree(res.tables, gb, "1 + 2 ^ 3 + 4"), "+(+(1, ^(2, 3)), 4)")
}

[test(description = "%nonassoc < turns its tie into an error cell: a < b parses, a < b < c is refused at the second < with < not expected")]
def test_nonassoc(t : T?) {
    var gb <- arith(["<", "+"])
    prec_nonassoc(gb, terms(gb, ["<"]))
    prec_left(gb, terms(gb, ["+"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"))
    t |> equal(tb.conflicts, 4)
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.nonassoc_errors, 1)
    t |> equal(res.report.by_precedence, 3)
    t |> equal(res.report.by_default, 0)
    t |> equal(res.tables.conflicts, 0)
    t |> equal(length(res.tables.alt), 0)
    check_accounted(t, tb, res)
    for (c in res.report.cells) {
        if (c.how == PrecHow.nonassoc) {
            t |> equal(c.term, term_id(gb, "<"))
            t |> equal(c.chosen, 0)
            t |> equal(length(c.removed), 2)
            t |> equal(res.tables.action[c.state * res.tables.nterms + c.term], 0)
        }
    }
    t |> equal(parse_tree(res.tables, gb, "a < b"), "<(a, b)")
    t |> equal(parse_tree(res.tables, gb, "a < b + c"), "<(a, +(b, c))")
    t |> equal(parse_tree(res.tables, gb, "a + b < c"), "<(+(a, b), c)")
    let r <- lr_parse(res.tables, tokens(gb, "a < b < c"))
    t |> success(!r.ok)
    t |> equal(r.pos, 3)
    t |> equal(r.token, term_id(gb, "<"))
    t |> success(find_index(r.expected, term_id(gb, "<")) < 0, "< is not expected")
    t |> equal(r.expected, [term_id(gb, "+"), res.tables.eof])
}

[test(description = "a non-associative tie errs the whole cell: a reduce without precedence in it is removed with the tied shift and reduce, and recorded")]
def test_nonassoc_whole_cell(t : T?) {
    var gb : LalrBuilder
    prod(gb, "E", "E < E")
    prod(gb, "E", "E < B")
    prod(gb, "B", "E")
    prod(gb, "E", "num")
    prec_nonassoc(gb, terms(gb, ["<"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"))
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.nonassoc_errors, 1)
    check_accounted(t, tb, res)
    for (c in res.report.cells) {
        if (c.how == PrecHow.nonassoc) {
            t |> equal(length(c.removed), 3)
        }
    }
}

[test(description = "a %prec override gives unary minus a level above *, so - 1 * 2 is *(-1, 2); without it the minus takes the precedence of -")]
def test_prec_override(t : T?) {
    var gb <- arith(["+", "-", "*"])
    let neg = prod(gb, "E", "- E")
    prec_left(gb, terms(gb, ["+", "-"]))
    prec_left(gb, terms(gb, ["*"]))
    let e = rule_id(gb, "E")
    {
        let res <- resolve_precedence(build_lalr(gb, e), gb)
        t |> equal(res.report.by_default, 0)
        t |> equal(parse_tree(res.tables, gb, "- 1 * 2"), "-*(1, 2)")
    }
    prec_right(gb, terms(gb, ["UMINUS"]))
    prec_of_production(gb, neg, term_id(gb, "UMINUS"))
    let tb <- build_lalr(gb, e)
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_precedence, tb.conflicts)
    t |> equal(res.report.by_default, 0)
    t |> equal(res.tables.conflicts, 0)
    t |> equal(parse_tree(res.tables, gb, "- 1 * 2"), "*(-1, 2)")
    t |> equal(parse_tree(res.tables, gb, "1 - - 2 - 3"), "-(-(1, -2), 3)")
}

[test(description = "a cell whose production has no precedence stays a conflict: resolved by the default shift, counted and kept in alt")]
def test_unresolved_default_shift(t : T?) {
    var gb <- dangling_else()
    prec_right(gb, terms(gb, ["else"]))
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_default, 1)
    t |> equal(res.report.by_precedence, 0)
    t |> equal(res.report.shift_reduce, 1)
    t |> equal(res.report.reduce_reduce, 0)
    t |> equal(res.tables.conflicts, 1)
    t |> equal(length(res.tables.alt), 1)
    t |> success(starts_with(res.tables.first_conflict, "shift/reduce conflict in state"),
                 res.tables.first_conflict)
    let c & = unsafe(res.report.cells[0])
    t |> equal(c.how, PrecHow.by_default)
    t |> success(c.chosen > 0, "the shift wins")
    t |> equal(length(c.kept), 1)
    t |> equal(describe_action(tb, c.kept[0]), "reduce S ::= if C then S")
    check_accounted(t, tb, res)
    let r <- lr_parse(res.tables, tokens(gb, "if cond then if cond then other else other"))
    t |> success(r.ok)
    let text = ("State 7 conflicts: 1 shift/reduce\n" +
        "    else  shift, and go to state 8\n" +
        "    else  [reduce using rule 1 (S ::= if C then S)]\n")
    t |> equal(format_report(res.report), text)
}

[test(description = "%nonassoc then below %nonassoc else settles the dangling else by precedence: the shift, no conflict left")]
def test_dangling_else_declared(t : T?) {
    var gb <- dangling_else()
    prec_nonassoc(gb, terms(gb, ["then"]))
    prec_nonassoc(gb, terms(gb, ["else"]))
    let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "S")), gb)
    t |> equal(res.report.by_precedence, 1)
    t |> equal(res.report.by_default, 0)
    t |> equal(res.tables.conflicts, 0)
    let r <- lr_parse(res.tables, tokens(gb, "if cond then if cond then other else other"))
    t |> success(r.ok)
    let ifs <- [for (p in r.reductions); length(res.tables.prods[p].rhs);
                where length(res.tables.prods[p].rhs) > 1]
    t |> equal(ifs, [6, 4])
}

[test(description = "a reduce/reduce cell on a lookahead with precedence ignores the precedence of the lookahead and of both productions and keeps the production that comes first in the grammar, reported as default")]
def test_reduce_reduce(t : T?) {
    for (order in [["A", "B"], ["B", "A"]]) {
        var gb : LalrBuilder
        prod(gb, "S", "A y")
        prod(gb, "S", "B y")
        let first = prod(gb, order[0], "x")
        let second = prod(gb, order[1], "x")
        prec_left(gb, terms(gb, ["lo"]))
        prec_left(gb, terms(gb, ["y"]))
        prec_left(gb, terms(gb, ["hi"]))
        prec_of_production(gb, first, term_id(gb, "lo"))
        prec_of_production(gb, second, term_id(gb, "hi"))
        let tb <- build_lalr(gb, rule_id(gb, "S"))
        t |> equal(tb.conflicts, 1)
        let res <- resolve_precedence(tb, gb)
        t |> equal(res.report.by_default, 1)
        t |> equal(res.report.by_precedence, 0)
        t |> equal(res.report.reduce_reduce, 1)
        t |> equal(res.report.shift_reduce, 0)
        t |> equal(res.tables.conflicts, 1)
        t |> success(starts_with(res.tables.first_conflict, "reduce/reduce conflict"),
                     res.tables.first_conflict)
        t |> equal(describe_action(tb, res.report.cells[0].chosen), "reduce {order[0]} ::= x")
        let text = format_report(res.report)
        t |> success(find(text, "conflicts: 1 reduce/reduce\n") >= 0, text)
        t |> success(find(text, "    y  [reduce using rule 4 ({order[1]} ::= x)]\n") >= 0, text)
        let r <- lr_parse(res.tables, tokens(gb, "x y"))
        t |> success(r.ok)
        t |> equal(describe_prod(tb, r.reductions[0]), "{order[0]} ::= x")
    }
}

[test(description = "a shift/reduce cell whose lookahead has no precedence stays a default conflict though its production has one")]
def test_lookahead_without_precedence(t : T?) {
    var gb : LalrBuilder
    let add = prod(gb, "E", "E + E")
    prod(gb, "E", "num")
    prec_left(gb, terms(gb, ["P"]))
    prec_of_production(gb, add, term_id(gb, "P"))
    let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "E")), gb)
    t |> equal(res.report.by_default, 1)
    t |> equal(res.report.by_precedence, 0)
    t |> equal(res.report.shift_reduce, 1)
}

[test(description = "prec_of_production on a production past the ones seen fills the gap with -1, no terminal, so the productions before it keep their last terminal's precedence")]
def test_prec_of_production_fill(t : T?) {
    var gb : LalrBuilder
    let t0 = term_id(gb, "t0")
    prec_of_production(gb, 2, t0)
    t |> equal(gb.prec_prods, [-1, -1, t0])
}

[test(description = "an accept and a reduce in one cell - a root that derives itself - is a reduce/reduce conflict the default settles on the accept, production 0, which has no precedence even when other productions do")]
def test_accept_in_conflict(t : T?) {
    var gb : LalrBuilder
    prod(gb, "S", "T")
    prod(gb, "S", "x")
    let back = prod(gb, "T", "S")
    prec_left(gb, terms(gb, ["x"]))
    prec_of_production(gb, back, term_id(gb, "x"))
    let tb <- build_lalr(gb, rule_id(gb, "S"))
    t |> equal(tb.conflicts, 1)
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.report.by_default, 1)
    t |> equal(res.report.reduce_reduce, 1)
    let c & = unsafe(res.report.cells[0])
    t |> equal(c.chosen, LALR_ACCEPT)
    t |> equal(describe_action(tb, c.kept[0]), "reduce T ::= S")
    t |> equal(format_report(res.report),
               "State 1 conflicts: 1 reduce/reduce\n    <end>  accept\n    <end>  [reduce using rule 3 (T ::= S)]\n")
    t |> success(lr_parse(res.tables, tokens(gb, "x")).ok)
}

[test(description = "a state's header counts only its default cells: a precedence-resolved shift beside a default one is not counted, two default cells sum")]
def test_report_header_counts(t : T?) {
    var gb <- arith(["+", "*"])
    prec_right(gb, terms(gb, ["*"]))
    let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "E")), gb)
    t |> equal(res.report.by_precedence, 1)
    t |> equal(res.report.by_default, 3)
    let text = ("State 7 conflicts: 2 shift/reduce\n"
        + "    +  shift, and go to state 4\n    +  [reduce using rule 1 (E ::= E + E)]\n"
        + "    *  shift, and go to state 5\n    *  [reduce using rule 1 (E ::= E + E)]\n"
        + "State 8 conflicts: 1 shift/reduce\n"
        + "    +  shift, and go to state 4\n    +  [reduce using rule 2 (E ::= E * E)]\n")
    t |> equal(format_report(res.report), text)
}

[test(description = "a cell with a shift and two reduces is one shift/reduce and one reduce/reduce conflict in the report, the shift chosen")]
def test_report_mixed_cell(t : T?) {
    var gb : LalrBuilder
    prod(gb, "S", "A y")
    prod(gb, "S", "B y")
    prod(gb, "S", "x y")
    prod(gb, "A", "x")
    prod(gb, "B", "x")
    let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "S")), gb)
    t |> equal(res.report.by_default, 1)
    t |> equal(res.report.shift_reduce, 1)
    t |> equal(res.report.reduce_reduce, 1)
    t |> equal(length(res.report.cells[0].kept), 2)
    let cell = res.report.cells[0].state * res.tables.nterms + term_id(gb, "y")
    t |> equal(res.tables.alt?[cell] ?? [0], res.report.cells[0].kept)
    let text = ("State 4 conflicts: 1 shift/reduce, 1 reduce/reduce\n" +
        "    y  shift, and go to state 7\n" +
        "    y  [reduce using rule 4 (A ::= x)]\n" +
        "    y  [reduce using rule 5 (B ::= x)]\n")
    t |> equal(format_report(res.report), text)
    t |> success(lr_parse(res.tables, tokens(gb, "x y")).ok)
}

[test(description = "tables with no conflict come back equal and the report is empty")]
def test_no_conflicts(t : T?) {
    var gb : LalrBuilder
    prod(gb, "E", "E + T")
    prod(gb, "E", "T")
    prod(gb, "T", "id")
    prec_left(gb, terms(gb, ["+"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"))
    let res <- resolve_precedence(tb, gb)
    t |> equal(length(res.report.cells), 0)
    t |> equal(res.tables.action, tb.action)
    t |> equal(res.tables.conflicts, 0)
}

// the resolved tables again with their default reductions set under `policy`
def private resolved_under(res : PrecResult; policy : DefaultReduction) : LalrTables {
    var c := res.tables
    set_default_reductions(c, policy)
    return <- c
}

[test(description = "default reductions are set on the resolved rows under the input's value: under most E ::= E + E . whose + shift %left took out reads no token, under consistent it has no default since the state had a shift before resolution; trees are the same under all three values")]
def test_defaults_after_precedence(t : T?) {
    var gb <- arith(["+"])
    prec_left(gb, terms(gb, ["+"]))
    let tb <- build_lalr(gb, rule_id(gb, "E"), DefaultReduction.consistent)
    t |> equal(tb.default_reduction, DefaultReduction.consistent)
    let res <- resolve_precedence(tb, gb)
    t |> equal(res.tables.default_reduction, DefaultReduction.consistent)
    let most <- resolved_under(res, DefaultReduction.most)
    var found = 0
    for (s in range(most.nstates)) {
        let p = most.defred[s]
        continue if (p < 0 || describe_prod(most, p) != "E ::= E + E")
        found++
        t |> success(most.defaulted[s], "under most the resolved row is the default alone")
        t |> equal(res.tables.defred[s], -1, "not consistent: a shift on + before resolution")
        t |> equal(res.tables.consistent[s], -1)
    }
    t |> equal(found, 1)
    for (policy in [DefaultReduction.most, DefaultReduction.consistent, DefaultReduction.accepting]) {
        let pt <- resolved_under(res, policy)
        for (text, tree in ["1 + 2 + 3", "( 1 + 2 ) + 3", "1"], ["+(+(1, 2), 3)", "+(+(1, 2), 3)", "1"]) {
            t |> equal(parse_tree(pt, gb, text), tree, "{policy}")
        }
    }
    let r <- lr_parse(most, tokens(gb, "1 + + 2"))
    t |> equal(r.pos, 2)
    t |> equal(r.expected, [term_id(gb, "("), term_id(gb, "num")])
}

[test(description = "under most a %nonassoc error cell stays an error in a state with a default reduction: a < b < c is refused at the second < in E ::= E < E . after two reductions, the default not taken")]
def test_nonassoc_keeps_error_under_most(t : T?) {
    var gb <- arith(["<", "+"])
    prec_nonassoc(gb, terms(gb, ["<"]))
    prec_left(gb, terms(gb, ["+"]))
    let res <- resolve_precedence(build_lalr(gb, rule_id(gb, "E")), gb)
    t |> equal(res.tables.default_reduction, DefaultReduction.most)
    t |> equal(length(res.tables.no_default), 1)
    let r <- lr_parse(res.tables, tokens(gb, "a < b < c"))
    t |> success(!r.ok)
    t |> equal(r.pos, 3)
    t |> equal(length(r.reductions), 2)
    t |> equal(describe_prod(res.tables, res.tables.defred[r.state]), "E ::= E < E")
    t |> success(!res.tables.defaulted[r.state], "the error cell keeps the state reading")
}

//! `E ::= E op E` for `+ - ^ <` and `num`, with `+` and `-` left, `^` right, `<` nonassoc: every
//! kind of conflict precedence resolves, and with `*` undeclared a conflict left to the default
def private assoc_grammar() : LalrBuilder {
    var inscope ops <- ["+", "-", "^", "<", "*"]
    var gb <- arith(ops)
    var inscope lt <- [term_id(gb, "<")]
    var inscope sum <- [term_id(gb, "+"), term_id(gb, "-")]
    var inscope pow <- [term_id(gb, "^")]
    prec_nonassoc(gb, lt)
    prec_left(gb, sum)
    prec_right(gb, pow)
    return <- gb
}

[test(description = "precedence resolution and the grammar-text reader free what they do not return, on the success path and on each error path: after a warm-up, 10 and then 20 calls leave the live heap where it was - the prec_* declarations, resolve_precedence on a grammar whose conflicts left, right, nonassoc and the default resolve, format_report, conflict_warning, conflict_mismatch, parse_rhs on a good right-hand side and on each kind it rejects, grammar_from_text on a good grammar with precedence lines and on every kind of error")]
def test_prec_and_text_heap_flat(t : T?) {
    var inscope gb <- assoc_grammar()
    var inscope tb <- build_lalr(gb, rule_id(gb, "E"))
    t |> success(!empty(tb.alt), "the grammar has conflicts")
    var inscope res <- resolve_precedence(tb, gb)
    t |> success(res.report.by_precedence > 0 && res.report.nonassoc_errors > 0 && res.report.by_default > 0)
    expect_heap_flat(t, "prec declarations") {
        var inscope ops <- ["+", "*"]
        var inscope g2 <- arith(ops)
        var inscope ids <- [term_id(g2, "+")]
        prec_left(g2, ids)
        prec_right(g2, ids)
        prec_nonassoc(g2, ids)
        prec_of_production(g2, 0, term_id(g2, "*"))
    }
    expect_heap_flat(t, "resolve_precedence") {
        var inscope r <- resolve_precedence(tb, gb)
    }
    expect_heap_flat(t, "reports") {
        let a = format_report(res.report)
        let b = conflict_warning("e", res.report)
        let c = conflict_mismatch("e", res.report, 0, 0)
        let d = conflict_mismatch("e", res.report, -1)
    }
    expect_heap_flat(t, "name and quote helpers") {
        var inscope q <- [uint8('\''), uint8('x'), uint8('\'')]
        let _a = quoted_char(q, 0)
        let _b = is_name_start('a') && is_name_char('1')
    }
    for (text in ["a 'b' %prec c", "a %prec c d", "a ''", "a 'b' %prec 'c' 'd'", "a @", "a %prec"]) {
        expect_heap_flat(t, text) {
            var inscope r <- parse_rhs(text)
        }
    }
    var inscope tokens <- {"N" => 256, "M" => 256}
    for (kind in range(7)) {
        expect_heap_flat(t, "grammar_from_text kind {kind}") {
            var inscope rules : array<TextRule>
            var inscope precs : array<TextPrec>
            var root = ""
            if (kind == 0) {
                rules |> push(TextRule(lhs = "e", rhs = "e '+' e"))
                rules |> push(TextRule(lhs = "e", rhs = "e '-' e %prec UMINUS"))
                rules |> push(TextRule(lhs = "e", rhs = "N"))
                var inscope pr = TextPrec(assoc = PrecAssoc.left, names <- ["'+'", "-", "N"])
                precs |> emplace(pr)
            } elif (kind == 1) {
                rules |> push(TextRule(lhs = "e", rhs = "e UNDECLARED"))
            } elif (kind == 2) {
                rules |> push(TextRule(lhs = "e", rhs = "N"))
                var inscope pr = TextPrec(assoc = PrecAssoc.right, names <- ["'ab'"])
                precs |> emplace(pr)
            } elif (kind == 3) {
                rules |> push(TextRule(lhs = "e", rhs = "N"))
                root = "nope"
            } elif (kind == 4) {
                rules |> push(TextRule(lhs = "e", rhs = "N @"))
            } elif (kind == 5) {
                rules |> push(TextRule(lhs = "e", rhs = "N M"))
            }
            var inscope g <- grammar_from_text(rules, precs, root, tokens)
        }
    }
}
