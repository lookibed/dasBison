options gen2
options indenting = 4

require dastest/testing_boost public
require bison/bison_macro
require flex/flex_macro
require daslib/strings_boost

enum Tok {
    NUM = 256
    ID = 257
}

[flex]
def lx(var lx : FlexLexer) : bool {
    rule("[0-9]+") {
        lx |> emit(Tok.NUM)
    }
    rule("[a-z]+") {
        lx |> emit(Tok.ID)
    }
    rule("\\+") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ \\n]+") {
    }
}

def hook(_p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let want = join([for (x in invoke(expected)); r.names[x]], ", ")
    return BisonAnswer(text = "hook: {r.name} term {r.term} takes_end {r.takes_end} states {length(r.states)} positions {length(r.read_positions)} want {want}")
}

[bison(tokens = Tok, lexer = lx)]
def dead_by_lalr(var p : Parser) : int {
    rule("e", "") <| $() => 1
    rule("d", "NUM") <| $(n : FlexToken) => 1
}

[bison(tokens = Tok, lexer = lx, builder = "dasLR1")]
def named_by_prec(var p : Parser) : int {
    prec_left("NUM")
    rule("e", "") <| $() => 1
}

[bison(tokens = Tok, lexer = lx, builder = "dasLR1", builder_check = true, default_reduction = "consistent")]
def dead_by_core(var p : Parser) : int {
    rule("e", "") <| $() => 1
    rule("d", "NUM") <| $(n : FlexToken) => 1
}

[bison(tokens = Tok, lexer = lx, on_error = hook, positions = true, builder = "dasLR1")]
def dead_hooked(var p : Parser) : int {
    rule("e", "") <| $() => 1
    rule("d", "NUM") <| $(n : FlexToken) => 1
}

[bison(tokens = Tok, lexer = lx, end_before = true, builder = "dasLR1")]
def dead_end_before(var p : Parser) : int {
    rule("e", "") <| $() => 1
    rule("d", "NUM") <| $(n : FlexToken) => 1
}

[bison(tokens = Tok, lexer = lx, expected_rr = 1, builder = "dasLR1", builder_check = true, default_reduction = "accepting")]
def two_empty(var p : Parser) : int {
    rule("a", "") <| $() => 1
    rule("b", "") <| $() => 2
    rule("s", "b") <| $(v : int) => v
    rule("s", "a") <| $(v : int) => v
    rule("d", "NUM") <| $(n : FlexToken) => 1
    root("s")
}

[bison(tokens = Tok, lexer = lx, builder = "dasLR1")]
def sum(var p : Parser) : int {
    prec_left("+")
    rule("e", "e '+' e") <| $(a, b : int) => a + b
    rule("e", "NUM") <| $(n : FlexToken) => to_int(text(p.lexer, n))
}

//! the value of `parse` over `src`, the error text after it, and whether a token stays pending
def private outcome(parse : function<(var p : Parser) : int>; src : string) : string {
    var p : Parser
    parser_open(p, src, "")
    let v = invoke(parse, p)
    return "{v} {p.err}{p.pending ? "pending" : ""}"
}

[test(description = "parsers of one module, each by the builder, policy and options it names: a grammar whose one token stands only in a precedence line or in a rule the root does not reach takes the empty input and refuses any token, two empty rules reduce by the first, and a sum beside them adds")]
def test_builders_in_one_module(t : T?) {
    for (parse in [@@dead_by_lalr, @@named_by_prec, @@dead_by_core, @@two_empty]) {
        for (_ in range(2)) {
            t |> equal(outcome(parse, ""), "1 ")
            t |> equal(outcome(parse, "1"), "0 1:1: unexpected NUM, expected one of: end of input")
            t |> equal(outcome(parse, "a"), "0 1:1: unexpected token kind 257, expected one of: end of input")
        }
    }
    t |> equal(outcome(@@sum, "1+2+3"), "6 ")
    t |> equal(outcome(@@sum, "1+"), "0 1:3: unexpected end of input, expected one of: NUM")
}

[test(description = "a grammar whose one token no reachable rule takes, built by the core: an on_error hook is told the token, the states and positions read and the end of input as the expected set, and with end_before the parse ends before any token, which stays pending")]
def test_unused_token_hook_and_end_before(t : T?) {
    t |> equal(outcome(@@dead_hooked, ""), "1 ")
    t |> equal(outcome(@@dead_hooked, "1"), "0 1:1: hook: NUM term 0 takes_end true states 2 positions 2 want end of input")
    t |> equal(outcome(@@dead_hooked, "a"), "0 1:1: hook: token kind 257 term -2 takes_end true states 2 positions 2 want end of input")
    t |> equal(outcome(@@dead_end_before, ""), "1 ")
    t |> equal(outcome(@@dead_end_before, "1"), "1 pending")
    t |> equal(outcome(@@dead_end_before, "a"), "1 pending")
}
