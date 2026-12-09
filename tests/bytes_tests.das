options gen2
options indenting = 4
// live-heap tests run on the persistent heap: under dastest the default heap gives a freed block's
// bytes back to heap_bytes_allocated only when it is the block allocated last, so a grown array's old
// buffers, a rehashed table's and any block freed out of order stay counted
options persistent_heap = true

require dastest/testing_boost public
require bison/bytes
require daslib/strings_boost
require _lalr_fixtures

def private range_set(lo, hi : int) : ByteSet {
    var bs : ByteSet
    for (b in range(lo, hi + 1)) {
        bs[b] = true
    }
    return bs
}

def private number_list() : tuple<gb : GrammarBuilder; root : int> {
    var gb : GrammarBuilder
    let list = rule_id(gb, "list")
    let num = rule_id(gb, "num")
    add_production(gb, list, [sym_rule(num)])
    add_production(gb, list, [sym_rule(list), sym_byte(','), sym_rule(num)])
    add_production(gb, num, [sym_bytes(range_set('0', '9'))])
    add_production(gb, num, [sym_rule(num), sym_bytes(range_set('0', '9'))])
    return <- (gb <- gb, root = list)
}

[test(description = "a comma-separated number list partitions into three byte classes and parses through the core")]
def test_number_list(t : T?) {
    let built <- number_list()
    let g <- build_grammar(built.gb, built.root)
    t |> equal(g.tables.err, "")
    t |> equal(g.nclasses, 3)
    t |> equal(g.tables.nterms, 4)
    t |> equal(g.tables.conflicts, 0)
    t |> equal(g.byte_class['0'], g.byte_class['9'])
    t |> success(g.byte_class['0'] != g.byte_class[','])
    t |> success(g.byte_class['a'] != g.byte_class[','] && g.byte_class['a'] != g.byte_class['5'])
    t |> equal(g.tables.term_names[g.byte_class[',']], "','")
    for (s in ["7", "12,3", "0,00,123"]) {
        t |> success(lr_parse_bytes(g, s).ok, s)
    }
    let r <- lr_parse_bytes(g, "12,,3")
    t |> success(!r.ok)
    t |> equal(r.pos, 3)
    t |> equal(r.expected, [g.byte_class['0']])
    let at_end <- lr_parse_bytes(g, "12,")
    t |> success(!at_end.ok)
    t |> equal(at_end.token, g.tables.eof)
    let junk <- lr_parse_bytes(g, "1a")
    t |> success(!junk.ok)
    t |> equal(junk.pos, 1)
}

[test(description = "a byte set spanning several classes becomes a set rule with one production per class, and a second use of the same set reuses that rule")]
def test_set_rule(t : T?) {
    var gb : GrammarBuilder
    let s = rule_id(gb, "s")
    add_production(gb, s, [sym_bytes(range_set('a', 'c')), sym_byte('x')])
    add_production(gb, s, [sym_byte('b'), sym_byte('y')])
    add_production(gb, s, [sym_bytes(range_set('a', 'c')), sym_byte('z')])
    let g <- build_grammar(gb, s)
    t |> equal(g.tables.err, "")
    t |> equal(g.nclasses, 6)
    t |> equal(g.byte_class['a'], g.byte_class['c'])
    let sets <- [for (n in g.tables.rule_names); n; where starts_with(n, "<set")]
    t |> equal(length(sets), 1)
    var set_prods = 0
    for (p in g.tables.prods) {
        set_prods += g.tables.rule_names[p.lhs] == sets[0] ? 1 : 0
    }
    t |> equal(set_prods, 2)
    for (w in ["ax", "bx", "cx", "by", "az", "cz"]) {
        t |> success(lr_parse_bytes(g, w).ok, w)
    }
    for (w in ["ay", "cy", "b", "xb"]) {
        t |> success(!lr_parse_bytes(g, w).ok, w)
    }
}

[test(description = "an empty byte set is a rule with no production and fails the build; the error names the first unproductive rule by id, as dasLR1 does")]
def test_byte_errors(t : T?) {
    let empty_set : ByteSet
    var gb : GrammarBuilder
    let s = rule_id(gb, "s")
    add_production(gb, s, [sym_byte('a'), sym_bytes(empty_set)])
    let g <- build_grammar(gb, s)
    t |> equal(g.tables.err, "rule 's' derives no terminal string")
    let sets <- [for (n in g.tables.rule_names); n; where starts_with(n, "<set")]
    t |> equal(length(sets), 1, "the empty set is a rule of its own")
    var gb2 : GrammarBuilder
    let s2 = rule_id(gb2, "s")
    let loop = rule_id(gb2, "loop")
    add_production(gb2, s2, [sym_rule(loop)])
    add_production(gb2, loop, [sym_byte('a'), sym_rule(loop)])
    t |> equal(build_grammar(gb2, s2).tables.err, "rule 's' derives no terminal string")
}

//! the live heap bytes `n` builds of a byte grammar with a set rule leave, every result held in an `inscope` local
def private byte_build_bytes(n : int) : uint64 {
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var inscope gb : GrammarBuilder
        let s = rule_id(gb, "s")
        add_production(gb, s, [sym_bytes(range_set('a', 'c')), sym_byte('x')])
        add_production(gb, s, [sym_byte('b'), sym_byte('y')])
        var inscope g <- build_grammar(gb, s)
        var inscope r <- lr_parse_bytes(g, "ax")
    }
    return heap_bytes_allocated() - before
}

[test(description = "build_grammar and lr_parse_bytes free their working storage: after a warm-up, the live heap after 20 builds and parses of a grammar with a set rule is the live heap after 10")]
def test_byte_build_heap_flat(t : T?) {
    byte_build_bytes(3)
    let b10 = byte_build_bytes(10)
    t |> equal(byte_build_bytes(20), b10)
    t |> equal(b10, 0ul)
}

[test(description = "every public function of bytes frees what it does not return: after a warm-up, 10 and then 20 calls leave the live heap where it was - the builder calls, build_grammar on a good grammar and on one whose rule has no production, byte_terms, and lr_parse_bytes accepting, refusing and over tables with err set")]
def test_byte_entries_heap_flat(t : T?) {
    var inscope gb : GrammarBuilder
    let s = rule_id(gb, "s")
    add_production(gb, s, [sym_bytes(range_set('a', 'c')), sym_byte('x')])
    var inscope g <- build_grammar(gb, s)
    var inscope bad_gb : GrammarBuilder
    let bs = rule_id(bad_gb, "s")
    add_production(bad_gb, bs, [sym_rule(rule_id(bad_gb, "u"))])
    var inscope bad <- build_grammar(bad_gb, bs)
    t |> success(!empty(bad.tables.err))
    expect_heap_flat(t, "builder calls") {
        var inscope b : GrammarBuilder
        let r = rule_id(b, "r")
        var inscope rhs <- [sym_rule(r), sym_byte('a'), sym_bytes(range_set('0', '9'))]
        add_production(b, r, rhs)
    }
    for (good in [true, false]) {
        expect_heap_flat(t, "build_grammar") {
            var inscope built <- build_grammar(good ? gb : bad_gb, 0)
        }
    }
    expect_heap_flat(t, "byte_terms") {
        var inscope terms <- byte_terms(g, "bx")
    }
    for (text in ["bx", "bb", ""]) {
        expect_heap_flat(t, text) {
            var inscope r <- lr_parse_bytes(g, text)
        }
    }
    expect_heap_flat(t, "err tables") {
        var inscope r <- lr_parse_bytes(bad, "x")
    }
}
