options gen2
options indenting = 4
// live-heap tests run on the persistent heap: under dastest the default heap gives a freed block's
// bytes back to heap_bytes_allocated only when it is the block allocated last, so a grown array's old
// buffers, a rehashed table's and any block freed out of order stay counted
options persistent_heap = true

require dastest/testing_boost public
require bison/bison_macro
require bison/grammar_text
require bison/lalr
require bison/prec
require flex/flex_macro
require daslib/debugger
require daslib/ast_boost
require daslib/templates_boost
require daslib/strings_boost
require daslib/enum_trait
require daslib/clargs
require daslib/fio
require daslib/module_path
require math
require _compile_issues
require _bison_run
require _helper_clash
require _finalize_lookup
require _finalize_other
require _container_clash

enum CTok {
    NUM = 256
}

[flex]
def calc_lex(var lx : FlexLexer) : bool {
    rule("[0-9]+(\\.[0-9]+)?") {
        lx |> emit(CTok.NUM)
    }
    rule("[\\-+*/()^<]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("@") {
        lx |> emit(70000)
    }
    rule("#") {
        lx |> emit(-5)
    }
    rule("[ \\t\\r\\n]+") {
    }
}

[bison(tokens = CTok, lexer = calc_lex)]
def calc(var p : Parser) : float {
    prec_left("+", "-")
    prec_left("*", "/")
    rule("expr", "expr '+' expr") <| $(a : float; b : float) : float {
        return a + b
    }
    rule("expr", "expr '-' expr") <| $(a, b : float) => a - b
    rule("expr", "expr '*' expr") <| $(a, b : float) => a * b
    rule("expr", "expr '/' expr") <| $(a, b : float) => a / b
    rule("expr", "'(' expr ')'") <| $(e : float) => e
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
    root("expr")
}

[test(description = "the [bison] calculator evaluates by its %left lines: * binds tighter than +, - associates left, parentheses group")]
def test_calc(t : T?) {
    t |> equal(run_parser(@@calc, "1+2*3"), "7")
    t |> equal(run_parser(@@calc, "(1+2)*3"), "9")
    t |> equal(run_parser(@@calc, "2-3-4"), "-5")
    t |> equal(run_parser(@@calc, "8/2/2"), "2")
    t |> equal(run_parser(@@calc, " 1.5 * (2 + 2) "), "6")
}

[test(description = "a refused token gives file:line:col, its name and the exact expected set; the end of input and a lexer error report the same way, with the default value")]
def test_calc_errors(t : T?) {
    t |> equal(run_parser(@@calc, "1+"),
               "0 calc.txt:1:3: unexpected end of input, expected one of: '(', NUM")
    t |> equal(run_parser(@@calc, "1 2"),
               "0 calc.txt:1:3: unexpected NUM, expected one of: '+', '-', '*', '/', end of input")
    t |> equal(run_parser(@@calc, "2*(3\n+)"),
               "0 calc.txt:2:2: unexpected ')', expected one of: '(', NUM")
    t |> equal(run_parser(@@calc, "1 + x"), "0 calc.txt:1:5: unexpected 'x'")
    var p : Parser
    parser_open(p, "(1", "")
    calc(p)
    t |> success(p.failed)
    t |> equal(p.err, "1:3: unexpected end of input, expected one of: '+', '-', '*', '/', ')'")
    t |> equal(p.line, 1)
    t |> equal(p.col, 3)
}

[test(description = "a token kind the grammar does not know - inside the kind map, past it, negative - is refused as token kind N; the end of input on a later line reports that line; a Parser opened again after a failure parses clean")]
def test_runtime_edges(t : T?) {
    let after_one = "expected one of: '+', '-', '*', '/', end of input"
    t |> equal(run_parser(@@calc, "1^2"), "0 calc.txt:1:2: unexpected token kind 94, {after_one}")
    t |> equal(run_parser(@@calc, "1@"), "0 calc.txt:1:2: unexpected token kind 70000, {after_one}")
    t |> equal(run_parser(@@calc, "1#"), "0 calc.txt:1:2: unexpected token kind -5, {after_one}")
    t |> equal(run_parser(@@calc, "1+\n\n  "),
               "0 calc.txt:3:3: unexpected end of input, expected one of: '(', NUM")
    var p : Parser
    parser_open(p, "1+", "")
    calc(p)
    t |> success(p.failed)
    parser_open(p, "2*3", "")
    t |> equal(calc(p), 6.0)
    t |> success(!p.failed)
    t |> equal(p.err, "")
}

var private uk_log : array<string>

// `s: n 'a' | 'q' | e 'y'; n: 'x' | 'x' 'b'; e: ε` over single letters, the actions of `n` and `e`
// logged: under most, `n: 'x'` is the default of the state after 'x' and `e: ε` of the start state,
// neither state defaulted; 'z' is a kind the grammar does not know
[bison(tokens = CTok, lexer = letter_lex)]
def uk_most(var p : Parser) : string {
    rule("s", "n 'a'") <| $(n : string) => "{n}a"
    rule("s", "'q'") <| $() => "q"
    rule("s", "e 'y'") <| $(e : string) => "{e}y"
    rule("n", "'x'") <| $() => uk_logged("n")
    rule("n", "'x' 'b'") <| $() => uk_logged("nb")
    rule("e", "") <| $() => uk_logged("e")
    root("s")
}

[bison(tokens = CTok, lexer = letter_lex, default_reduction = "consistent")]
def uk_consistent(var p : Parser) : string {
    rule("s", "n 'a'") <| $(n : string) => "{n}a"
    rule("s", "'q'") <| $() => "q"
    rule("s", "e 'y'") <| $(e : string) => "{e}y"
    rule("n", "'x'") <| $() => uk_logged("n")
    rule("n", "'x' 'b'") <| $() => uk_logged("nb")
    rule("e", "") <| $() => uk_logged("e")
    root("s")
}

[bison(tokens = CTok, lexer = letter_lex, default_reduction = "accepting")]
def uk_accepting(var p : Parser) : string {
    rule("s", "n 'a'") <| $(n : string) => "{n}a"
    rule("s", "'q'") <| $() => "q"
    rule("s", "e 'y'") <| $(e : string) => "{e}y"
    rule("n", "'x'") <| $() => uk_logged("n")
    rule("n", "'x' 'b'") <| $() => uk_logged("nb")
    rule("e", "") <| $() => uk_logged("e")
    root("s")
}

//! `what`, logged
def uk_logged(what : string) : string {
    uk_log |> push(what)
    return what
}

//! the terminals `letter_lex` reads from `src` through the kinds of `g`, -2 for a kind it does not know
def private uk_terms(g : TextGrammar; src : string) : array<int> {
    var p : Parser
    parser_open(p, src, "")
    var out : array<int>
    while (letter_lex(p.lexer)) {
        let term = find_index(g.term_kinds, p.lexer.tok.kind)
        out |> push(term >= 0 ? term : -2)
    }
    return <- out
}

//! `parse` over `src`: the log of actions, then the error or the value
def private uk_run(parse : function<(var p : Parser) : string>; src : string) : string {
    uk_log |> clear()
    var p : Parser
    parser_open(p, src, "")
    let v = invoke(parse, p)
    return "{uk_log} {p.failed ? p.err : v}"
}

[test(description = "a token kind the grammar does not know is refused as any wrong terminal is: the default reduction of the state it is read in runs first, with its action - under most, consistent and accepting; as the first token; in a state without a default it is refused at once; lr_parse over the same tables takes the same reductions")]
def test_unknown_kind_takes_defaults(t : T?) {
    let parsers <- [@@uk_most, @@uk_consistent, @@uk_accepting]
    let modes <- [DefaultReduction.most, DefaultReduction.consistent, DefaultReduction.accepting]
    // the input with the unknown 'z', the same with a known wrong token, that token, and the log before
    // the refusal under most, consistent and accepting
    let cases <- [("x z", "x q", "q", "[ n]", "[]", "[]"),
                  ("z", "a", "a", "[ e]", "[]", "[]"),
                  ("x b z", "x b q", "q", "[ nb]", "[ nb]", "[]")]
    for (parse, mode in parsers, modes) {
        for (c in cases) {
            let unknown = uk_run(parse, c._0)
            let known = uk_run(parse, c._1)
            let logged = mode == DefaultReduction.most ? c._3 : (mode == DefaultReduction.consistent ? c._4 : c._5)
            t |> success(starts_with(unknown, "{logged} "), "{mode} '{c._0}': {unknown}")
            t |> success(find(unknown, "unexpected token kind 122") >= 0, unknown)
            t |> equal(unknown, replace(known, "unexpected '{c._2}'", "unexpected token kind 122"), "{mode} '{c._0}'")
        }
    }
    let rules <- [TextRule(lhs = "s", rhs = "n 'a'"), TextRule(lhs = "s", rhs = "'q'"),
                  TextRule(lhs = "s", rhs = "e 'y'"), TextRule(lhs = "n", rhs = "'x'"),
                  TextRule(lhs = "n", rhs = "'x' 'b'"), TextRule(lhs = "e", rhs = "")]
    let precs : array<TextPrec>
    let g <- grammar_from_text(rules, precs, "s", {"NUM" => 256})
    t |> equal(g.err, "")
    for (mode in modes) {
        let res <- resolve_precedence(build_lalr(g.builder, g.root, mode), g.builder)
        for (c in cases) {
            var inscope unknown <- uk_terms(g, c._0)
            var inscope known <- uk_terms(g, c._1)
            let a <- lr_parse(res.tables, unknown)
            let k <- lr_parse(res.tables, known)
            t |> success(!a.ok && !k.ok)
            t |> equal(a.reductions, k.reductions, "{mode} '{c._0}'")
        }
        let first <- lr_parse(res.tables, [-2])
        t |> equal(length(first.reductions), mode == DefaultReduction.most ? 1 : 0, "{mode}: e reduced before the unknown first token")
    }
}

// `s: e 'y' | 'q' | 'w' f 'y'; f: g | 'v'; e: ε; g: ε` whose empty rule `e` refuses at its own
// position, the held token's, and whose `f: g` refuses at `g`'s, the position stack's; and
// `s: e 'y' | 'q'` with a reclassify hook that takes the unknown 'z' as 'y'
[bison(tokens = CTok, lexer = letter_lex)]
def uk_refusing(var p : Parser) : string {
    rule("s", "e 'y'") <| $(e : string) => "{e}y"
    rule("s", "'q'") <| $() => "q"
    rule("s", "'w' f 'y'") <| $(f : string) => "w{f}y"
    rule("f", "g") <| $(g : string) : string {
        bison_refuse(p, "at g", 1)
        return g
    }
    rule("f", "'v'") <| $() => "v"
    rule("e", "") <| $() : string {
        bison_refuse(p, "empty")
        return "e"
    }
    rule("g", "") <| $() => "g"
    root("s")
}

[bison(tokens = CTok, lexer = letter_lex, reclassify = uk_retag)]
def uk_retagged(var p : Parser) : string {
    rule("s", "e 'y'") <| $(e : string) => "{e}y"
    rule("s", "'q'") <| $() => "q"
    rule("e", "") <| $() => uk_logged("e")
    root("s")
}

//! the reclassify hook of `uk_retagged`: 'z' is taken as 'y'
def uk_retag(p : Parser) : int => p.lexer.tok.kind == 'z' ? 'y' : p.lexer.tok.kind

[test(description = "a token kind the grammar does not know is a held token to the reduces it is taken by default before: an empty rule's refusal names its position, and so does a later refusal naming the empty rule's symbol, as with a wrong known token; the reclassify hook is called after the action and can make it a kind the grammar knows")]
def test_unknown_kind_is_held(t : T?) {
    t |> equal(uk_run(@@uk_refusing, "  z"), "[] 1:3: empty")
    t |> equal(uk_run(@@uk_refusing, "  a"), "[] 1:3: empty")
    t |> equal(uk_run(@@uk_refusing, "w  z"), "[] 1:4: at g")
    t |> equal(uk_run(@@uk_refusing, "w  a"), "[] 1:4: at g")
    t |> equal(uk_run(@@uk_retagged, "z"), "[ e] ey")
    t |> equal(uk_run(@@uk_retagged, "y"), "[ e] ey")
}

enum TnTok {
    TYPE = 256
    NAME
    TYPENAME
}

//! a type-name lexer's token: the fields the driver reads and the word
struct TnToken {
    kind : int
    line : int
    col : int
    word : string
}

//! a lexer over blank-separated words that asks the parser's table of declared names: `type` is the
//! keyword, a declared name a TYPENAME, `;` itself, any other word a NAME
struct TnLexer {
    words : array<string>
    pos : int
    line : int
    col : int
    tok : TnToken
    failed : bool
    err : string
    file : string
    types : table<string>           //!< the names the `type NAME ;` actions declared
    kinds : array<int>              //!< the kind of every token given, in order
    given_at_action : array<int>    //!< per `type NAME ;` action: the tokens given when it ran
}

struct TnParser : ParserStatus {
    lexer : TnLexer
}

//! one word per call, its column its 1-based index; `?` is the lexer's error
def tn_scan(var lx : TnLexer) : bool {
    return false if (lx.pos >= length(lx.words))
    let w = lx.words[lx.pos]
    lx.pos++
    if (w == "?") {
        lx.failed = true
        lx.col = lx.pos
        lx.err = "1:{lx.pos}: no token starts with '?'"
        return false
    }
    lx.col = lx.pos + 1
    var kind = int(TnTok.NAME)
    if (w == ";") {
        kind = ';'
    } elif (w == "type") {
        kind = int(TnTok.TYPE)
    } elif (lx.types |> key_exists(w)) {
        kind = int(TnTok.TYPENAME)
    }
    lx.tok = TnToken(kind = kind, line = 1, col = lx.pos, word = w)
    lx.kinds |> push(kind)
    return true
}

//! `src`'s tree through `parse`, or the error after the default value; the token kinds the lexer
//! gave, the tokens given when each declaring action ran, and the parser's line:col
def private tn_run(parse : function<(var p : TnParser) : string>; src : string) : tuple<out : string; kinds : array<int>; given : array<int>; at : string> {
    var p : TnParser
    p.lexer.words <- [for (w in split(src, " ")); w]
    p.lexer.line = 1
    p.lexer.col = 1
    let v = invoke(parse, p)
    return <- (out = p.failed ? "{v}|{p.err}" : v, kinds <- p.lexer.kinds, given <- p.lexer.given_at_action,
               at = "{p.line}:{p.col}")
}

// the type-name language under bison's three lr.default-reduction values: `type NAME ;` declares
// NAME in the table the lexer asks, so the next statement can use it as a type
[bison(tokens = TnTok, lexer = tn_scan)]
def tn_most(var p : TnParser) : string {
    rule("prog", "stmt") <| $(s : string) => s
    rule("prog", "prog stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : TnToken) : string {
        p.lexer.types |> insert(n.word)
        p.lexer.given_at_action |> push(length(p.lexer.kinds))
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : TnToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : TnToken) => "expr({n.word})"
}

[bison(tokens = TnTok, lexer = tn_scan, default_reduction = "consistent")]
def tn_consistent(var p : TnParser) : string {
    rule("prog", "stmt") <| $(s : string) => s
    rule("prog", "prog stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : TnToken) : string {
        p.lexer.types |> insert(n.word)
        p.lexer.given_at_action |> push(length(p.lexer.kinds))
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : TnToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : TnToken) => "expr({n.word})"
}

[bison(tokens = TnTok, lexer = tn_scan, default_reduction = "accepting")]
def tn_accepting(var p : TnParser) : string {
    rule("prog", "stmt") <| $(s : string) => s
    rule("prog", "prog stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : TnToken) : string {
        p.lexer.types |> insert(n.word)
        p.lexer.given_at_action |> push(length(p.lexer.kinds))
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : TnToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : TnToken) => "expr({n.word})"
}

[test(description = "under most and consistent the action of `type T ;` runs before the lexer is asked for the next token, so the lexer gives T as a TYPENAME; under accepting it runs after, T comes as a NAME and `T x` is refused at x")]
def test_action_before_next_token(t : T?) {
    let src = "type T ; T x ; y ;"
    let typename = int(TnTok.TYPENAME)
    let name = int(TnTok.NAME)
    let kinds_seen <- [int(TnTok.TYPE), name, ';', typename, name, ';', name, ';']
    for (parse in [@@tn_most, @@tn_consistent]) {
        let r <- tn_run(parse, src)
        t |> equal(r.out, "type(T) var(T x) expr(y)")
        t |> equal(r.kinds, kinds_seen)
    }
    let old <- tn_run(@@tn_accepting, src)
    t |> equal(old.out, "|1:5: unexpected NAME, expected one of: ';'")
    t |> equal(old.kinds, [int(TnTok.TYPE), name, ';', name, name])
}

[test(description = "the lexer has given exactly the tokens of the statement when the action that ends it runs: 3 and then 3 more under most and consistent, one token past it (4, 7) under accepting; a declared name a later statement uses as a type reads as one under every value once a token separates them")]
def test_tokens_given_at_action(t : T?) {
    let src = "type A ; type B ; A a ;"
    for (parse in [@@tn_most, @@tn_consistent]) {
        let r <- tn_run(parse, src)
        t |> equal(r.given, [3, 6])
        t |> equal(r.out, "type(A) type(B) var(A a)")
    }
    let old <- tn_run(@@tn_accepting, src)
    t |> equal(old.given, [4, 7])
    t |> equal(old.out, "type(A) type(B) var(A a)")
}

enum ScTok {
    TYPE = 256
    NAME
    TYPENAME
    IF
    ELSE
    FN
}

//! a scope-language token: the fields the driver reads and the word
struct ScToken {
    kind : int
    line : int
    col : int
    word : string
}

//! a lexer over blank-separated words that asks its own scope stack: a declared name is a
//! TYPENAME; with `oracle` it asks nothing, and a word written `@T` is the TYPENAME T
struct ScLexer {
    words : array<string>
    pos : int
    line : int
    col : int
    tok : ScToken
    failed : bool
    err : string
    file : string
    oracle : bool
    declared : array<string>        //!< the declared type names, innermost scope last
    marks : array<int>              //!< per open scope: the length of `declared` when it opened
    params : array<string>          //!< a function head's parameters, declared when its body opens
    held : array<string>            //!< the word of the held token at each reclassify call
    forced : string                 //!< a word the reclassify hook turns into an ELSE
}

struct ScParser : ParserStatus {
    lexer : ScLexer
}

//! the kind of word `w` as the scope stack has it now
def sc_kind(lx : ScLexer; w : string) : int {
    if (w == "type") {
        return int(ScTok.TYPE)
    } elif (w == "if") {
        return int(ScTok.IF)
    } elif (w == "else") {
        return int(ScTok.ELSE)
    } elif (w == "fn") {
        return int(ScTok.FN)
    } elif (length(w) == 1 && find(";()\{\}", w) >= 0) {
        return first_character(w)
    }
    return int(!lx.oracle && find_index(lx.declared, w) >= 0 ? ScTok.TYPENAME : ScTok.NAME)
}

//! one word per call, its column its 1-based index
def sc_scan(var lx : ScLexer) : bool {
    return false if (lx.pos >= length(lx.words))
    var w = lx.words[lx.pos]
    lx.pos++
    lx.col = lx.pos + 1
    let typed = lx.oracle && starts_with(w, "@")
    w = typed ? slice(w, 1) : w
    lx.tok = ScToken(kind = typed ? int(ScTok.TYPENAME) : sc_kind(lx, w), line = 1, col = lx.pos, word = w)
    return true
}

//! the reclassify hook: the held token's kind as the scope stack has it now, ELSE for the forced word
def sc_reclassify(var p : ScParser) : int {
    p.lexer.held |> push(p.lexer.tok.word)
    return p.lexer.tok.word == p.lexer.forced ? int(ScTok.ELSE) : sc_kind(p.lexer, p.lexer.tok.word)
}

//! a scope opens: the function head's parameters are its first names
def sc_open(var lx : ScLexer) {
    lx.marks |> push(length(lx.declared))
    lx.declared |> push_from(lx.params)
    lx.params |> clear()
}

//! the innermost scope closes: its names are gone
def sc_close(var lx : ScLexer) {
    lx.declared |> resize(lx.marks[length(lx.marks) - 1])
    lx.marks |> pop()
}

//! `src`'s tree through `parse` (the error after the default value on a failure) and the words the
//! reclassify hook was called on
def private sc_run(parse : function<(var p : ScParser) : string>; src : string; oracle : bool = false;
                   forced : string = "") : tuple<out : string; held : array<string>> {
    var p : ScParser
    p.lexer.words <- [for (w in split(src, " ")); w]
    p.lexer.line = 1
    p.lexer.col = 1
    p.lexer.oracle = oracle
    p.lexer.forced = forced
    let v = invoke(parse, p)
    return <- (out = p.failed ? "{v}|{p.err}" : v, held <- p.lexer.held)
}

// the scope language: an `if` is a scope its head opens and its reduce closes, after the token past
// it is read to see it is no `else`; a function body is a scope of the head's parameter, opened by
// the empty `body_open` after the token past `{` is read; `type NAME ;` declares in the innermost
[bison(tokens = ScTok, lexer = sc_scan, expected = 1, reclassify = sc_reclassify)]
def sc_most(var p : ScParser) : string {
    rule("prog", "item")
    rule("prog", "prog item") <| $(a, s : string) => "{a} {s}"
    rule("item", "stmt")
    rule("item", "fn_head body") <| $(h, b : string) => "fn {h} {b}"
    rule("fn_head", "FN NAME '(' NAME ')'") <| $(f, n, x : ScToken) : string {
        p.lexer.params |> push(x.word)
        return "{n.word}({x.word})"
    }
    rule("body", "'\{' '\}'") <| $() => "\{\}"
    rule("body", "'\{' body_open stmts '\}'") <| $(s : string) : string {
        sc_close(p.lexer)
        return "\{{s}\}"
    }
    rule("body_open", "") <| $() {
        sc_open(p.lexer)
    }
    rule("stmts", "stmt")
    rule("stmts", "stmts stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : ScToken) : string {
        p.lexer.declared |> push(n.word)
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : ScToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : ScToken) => "expr({n.word})"
    rule("stmt", "if_head stmt") <| $(c, s : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s})"
    }
    rule("stmt", "if_head stmt ELSE stmt") <| $(c, s : string; e : ScToken; s2 : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s} else {s2})"
    }
    rule("if_head", "IF '(' NAME ')'") <| $(i, n : ScToken) : string {
        sc_open(p.lexer)
        return n.word
    }
}

[bison(tokens = ScTok, lexer = sc_scan, expected = 1, reclassify = sc_reclassify, default_reduction = "consistent")]
def sc_consistent(var p : ScParser) : string {
    rule("prog", "item")
    rule("prog", "prog item") <| $(a, s : string) => "{a} {s}"
    rule("item", "stmt")
    rule("item", "fn_head body") <| $(h, b : string) => "fn {h} {b}"
    rule("fn_head", "FN NAME '(' NAME ')'") <| $(f, n, x : ScToken) : string {
        p.lexer.params |> push(x.word)
        return "{n.word}({x.word})"
    }
    rule("body", "'\{' '\}'") <| $() => "\{\}"
    rule("body", "'\{' body_open stmts '\}'") <| $(s : string) : string {
        sc_close(p.lexer)
        return "\{{s}\}"
    }
    rule("body_open", "") <| $() {
        sc_open(p.lexer)
    }
    rule("stmts", "stmt")
    rule("stmts", "stmts stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : ScToken) : string {
        p.lexer.declared |> push(n.word)
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : ScToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : ScToken) => "expr({n.word})"
    rule("stmt", "if_head stmt") <| $(c, s : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s})"
    }
    rule("stmt", "if_head stmt ELSE stmt") <| $(c, s : string; e : ScToken; s2 : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s} else {s2})"
    }
    rule("if_head", "IF '(' NAME ')'") <| $(i, n : ScToken) : string {
        sc_open(p.lexer)
        return n.word
    }
}

[bison(tokens = ScTok, lexer = sc_scan, expected = 1, reclassify = sc_reclassify, default_reduction = "accepting")]
def sc_accepting(var p : ScParser) : string {
    rule("prog", "item")
    rule("prog", "prog item") <| $(a, s : string) => "{a} {s}"
    rule("item", "stmt")
    rule("item", "fn_head body") <| $(h, b : string) => "fn {h} {b}"
    rule("fn_head", "FN NAME '(' NAME ')'") <| $(f, n, x : ScToken) : string {
        p.lexer.params |> push(x.word)
        return "{n.word}({x.word})"
    }
    rule("body", "'\{' '\}'") <| $() => "\{\}"
    rule("body", "'\{' body_open stmts '\}'") <| $(s : string) : string {
        sc_close(p.lexer)
        return "\{{s}\}"
    }
    rule("body_open", "") <| $() {
        sc_open(p.lexer)
    }
    rule("stmts", "stmt")
    rule("stmts", "stmts stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : ScToken) : string {
        p.lexer.declared |> push(n.word)
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : ScToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : ScToken) => "expr({n.word})"
    rule("stmt", "if_head stmt") <| $(c, s : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s})"
    }
    rule("stmt", "if_head stmt ELSE stmt") <| $(c, s : string; e : ScToken; s2 : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s} else {s2})"
    }
    rule("if_head", "IF '(' NAME ')'") <| $(i, n : ScToken) : string {
        sc_open(p.lexer)
        return n.word
    }
}

[bison(tokens = ScTok, lexer = sc_scan, expected = 1)]
def sc_plain(var p : ScParser) : string {
    rule("prog", "item")
    rule("prog", "prog item") <| $(a, s : string) => "{a} {s}"
    rule("item", "stmt")
    rule("item", "fn_head body") <| $(h, b : string) => "fn {h} {b}"
    rule("fn_head", "FN NAME '(' NAME ')'") <| $(f, n, x : ScToken) : string {
        p.lexer.params |> push(x.word)
        return "{n.word}({x.word})"
    }
    rule("body", "'\{' '\}'") <| $() => "\{\}"
    rule("body", "'\{' body_open stmts '\}'") <| $(s : string) : string {
        sc_close(p.lexer)
        return "\{{s}\}"
    }
    rule("body_open", "") <| $() {
        sc_open(p.lexer)
    }
    rule("stmts", "stmt")
    rule("stmts", "stmts stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : ScToken) : string {
        p.lexer.declared |> push(n.word)
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : ScToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : ScToken) => "expr({n.word})"
    rule("stmt", "if_head stmt") <| $(c, s : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s})"
    }
    rule("stmt", "if_head stmt ELSE stmt") <| $(c, s : string; e : ScToken; s2 : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s} else {s2})"
    }
    rule("if_head", "IF '(' NAME ')'") <| $(i, n : ScToken) : string {
        sc_open(p.lexer)
        return n.word
    }
}

[bison(tokens = ScTok, lexer = sc_scan, expected = 1, default_reduction = "accepting")]
def sc_plain_accepting(var p : ScParser) : string {
    rule("prog", "item")
    rule("prog", "prog item") <| $(a, s : string) => "{a} {s}"
    rule("item", "stmt")
    rule("item", "fn_head body") <| $(h, b : string) => "fn {h} {b}"
    rule("fn_head", "FN NAME '(' NAME ')'") <| $(f, n, x : ScToken) : string {
        p.lexer.params |> push(x.word)
        return "{n.word}({x.word})"
    }
    rule("body", "'\{' '\}'") <| $() => "\{\}"
    rule("body", "'\{' body_open stmts '\}'") <| $(s : string) : string {
        sc_close(p.lexer)
        return "\{{s}\}"
    }
    rule("body_open", "") <| $() {
        sc_open(p.lexer)
    }
    rule("stmts", "stmt")
    rule("stmts", "stmts stmt") <| $(a, s : string) => "{a} {s}"
    rule("stmt", "TYPE NAME ';'") <| $(k, n : ScToken) : string {
        p.lexer.declared |> push(n.word)
        return "type({n.word})"
    }
    rule("stmt", "TYPENAME NAME ';'") <| $(ty, n : ScToken) => "var({ty.word} {n.word})"
    rule("stmt", "NAME ';'") <| $(n : ScToken) => "expr({n.word})"
    rule("stmt", "if_head stmt") <| $(c, s : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s})"
    }
    rule("stmt", "if_head stmt ELSE stmt") <| $(c, s : string; e : ScToken; s2 : string) : string {
        sc_close(p.lexer)
        return "if({c}: {s} else {s2})"
    }
    rule("if_head", "IF '(' NAME ')'") <| $(i, n : ScToken) : string {
        sc_open(p.lexer)
        return n.word
    }
}

[test(description = "reclassify: an if's scope closes in the if's reduce, after the token past it is read as a TYPENAME of that scope; the hook makes it a NAME again under most, consistent and accepting, the tree the oracle lexer gives; without the hook the token stays a TYPENAME and is refused")]
def test_reclassify_if_scope(t : T?) {
    let src = "type A ; if ( c ) type T ; T ; A a ;"
    let tree = "type(A) if(c: type(T)) expr(T) var(A a)"
    t |> equal(sc_run(@@sc_plain, "type A ; if ( c ) type T ; T ; @A a ;", true).out, tree)
    for (parse in [@@sc_most, @@sc_consistent, @@sc_accepting]) {
        t |> equal(sc_run(parse, src).out, tree)
    }
    t |> equal(sc_run(@@sc_plain, src).out, "|1:12: unexpected ';', expected one of: NAME")
    t |> equal(sc_run(@@sc_plain_accepting, src).out, tree)
}

[test(description = "reclassify: a function body's scope is opened by an empty rule's action after the token past the opening brace is read as a NAME, and closed by the body's action; the hook makes the parameter a TYPENAME inside and a NAME after, under most, consistent and accepting, the oracle lexer's tree; without the hook the first use is refused")]
def test_reclassify_function_body(t : T?) {
    let src = "fn f ( P ) \{ P x ; \} P ;"
    let tree = "fn f(P) \{var(P x)\} expr(P)"
    t |> equal(sc_run(@@sc_plain, "fn f ( P ) \{ @P x ; \} P ;", true).out, tree)
    for (parse in [@@sc_most, @@sc_consistent, @@sc_accepting]) {
        t |> equal(sc_run(parse, src).out, tree)
    }
    for (parse in [@@sc_plain, @@sc_plain_accepting]) {
        t |> equal(sc_run(parse, src).out, "|1:8: unexpected NAME, expected one of: ';'")
    }
}

[test(description = "reclassify: the hook is called after an action only while a token is held - never after a shift, after a pass-through, or after an action that ran before the next read: under most and consistent twice, on the token past the if; under accepting after every action but the two the end of input follows, each on the token read before it; never at the end of input")]
def test_reclassify_calls(t : T?) {
    let src = "x ; if ( c ) y ; z ;"
    t |> equal(join(sc_run(@@sc_most, src).held, " "), "z z")
    t |> equal(join(sc_run(@@sc_consistent, src).held, " "), "z z")
    t |> equal(join(sc_run(@@sc_accepting, src).held, " "), "if y z z z")
}

[test(description = "reclassify: a token the hook turns into a kind the state refuses is reported as that kind, with the expected set of the state it is refused in; under accepting the same word is re-decided while the if still takes an ELSE, so it is shifted as one and the next token is refused")]
def test_reclassify_error(t : T?) {
    t |> equal(sc_run(@@sc_most, "if ( c ) x ; y ;", false, "y").out,
               "|1:7: unexpected ELSE, expected one of: FN, NAME, TYPE, TYPENAME, IF, end of input")
    t |> equal(sc_run(@@sc_accepting, "if ( c ) x ; y ;", false, "y").out,
               "|1:8: unexpected ';', expected one of: NAME, TYPE, TYPENAME, IF")
}

[test(description = "a lexer error at the token after `type T ;` comes after the statement's defaulted reduces under most and consistent - the action has run, with 3 tokens given - and before them under accepting, which reads first; the error's text and position are the lexer's under every value")]
def test_lexer_error_after_default_reduces(t : T?) {
    let src = "type T ; ?"
    for (parse in [@@tn_most, @@tn_consistent]) {
        let r <- tn_run(parse, src)
        t |> equal(r.out, "|1:4: no token starts with '?'")
        t |> equal(r.at, "1:4")
        t |> equal(r.given, [3])
    }
    let old <- tn_run(@@tn_accepting, src)
    t |> equal(old.out, "|1:4: no token starts with '?'")
    t |> equal(old.at, "1:4")
    t |> equal(length(old.given), 0)
}

[bison(tokens = CTok, lexer = calc_lex, default_reduction = "consistent")]
def calc_consistent(var p : Parser) : float {
    prec_left("+", "-")
    prec_left("*", "/")
    rule("expr", "expr '+' expr") <| $(a : float; b : float) : float {
        return a + b
    }
    rule("expr", "expr '-' expr") <| $(a, b : float) => a - b
    rule("expr", "expr '*' expr") <| $(a, b : float) => a * b
    rule("expr", "expr '/' expr") <| $(a, b : float) => a / b
    rule("expr", "'(' expr ')'") <| $(e : float) => e
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, default_reduction = "accepting")]
def calc_accepting(var p : Parser) : float {
    prec_left("+", "-")
    prec_left("*", "/")
    rule("expr", "expr '+' expr") <| $(a : float; b : float) : float {
        return a + b
    }
    rule("expr", "expr '-' expr") <| $(a, b : float) => a - b
    rule("expr", "expr '*' expr") <| $(a, b : float) => a * b
    rule("expr", "expr '/' expr") <| $(a, b : float) => a / b
    rule("expr", "'(' expr ')'") <| $(e : float) => e
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, default_reduction = "consistent")]
def assoc_consistent(var p : Parser) : float {
    prec_nonassoc("<")
    prec_left("+")
    prec_right("^")
    rule("expr", "expr '<' expr") <| $(a, b : float) => a < b ? 1.0 : 0.0
    rule("expr", "expr '+' expr") <| $(a, b : float) => a + b
    rule("expr", "expr '^' expr") <| $(a, b : float) => pow(a, b)
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
}

[bison(tokens = CTok, lexer = calc_lex, default_reduction = "accepting")]
def assoc_accepting(var p : Parser) : float {
    prec_nonassoc("<")
    prec_left("+")
    prec_right("^")
    rule("expr", "expr '<' expr") <| $(a, b : float) => a < b ? 1.0 : 0.0
    rule("expr", "expr '+' expr") <| $(a, b : float) => a + b
    rule("expr", "expr '^' expr") <| $(a, b : float) => pow(a, b)
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
}

enum LoopTok {
    X = 1
}

[flex]
def loop_lex(var lx : FlexLexer) : bool {
    rule("x") {
        lx |> emit(LoopTok.X)
    }
}

// A ::= B ::= A is a cycle: on the end of input the primary reduce runs A ::= B, then B ::= A,
// forever, until the cap
[bison(tokens = LoopTok, lexer = loop_lex)]
def reduce_loop(var p : Parser) : int {
    rule("A", "B") <| $(b : int) => b
    rule("S", "B") <| $(b : int) => b
    rule("B", "A")
    rule("B", "X") <| $(x : FlexToken) => 1
    root("S")
}

[test(description = "a grammar whose primary actions reduce in a cycle stops at the reduce cap and fails as a syntax error, the default value returned")]
def test_reduce_loop(t : T?) {
    var p : Parser
    parser_open(p, "x")
    t |> equal(reduce_loop(p), 0)
    t |> success(p.failed)
    t |> equal(p.err, "1:2: unexpected end of input, expected one of: ")
}

// `<` is non-associative below `+`, `^` right-associative above it
[bison(tokens = CTok, lexer = calc_lex)]
def assoc(var p : Parser) : float {
    prec_nonassoc("<")
    prec_left("+")
    prec_right("^")
    rule("expr", "expr '<' expr") <| $(a, b : float) => a < b ? 1.0 : 0.0
    rule("expr", "expr '+' expr") <| $(a, b : float) => a + b
    rule("expr", "expr '^' expr") <| $(a, b : float) => pow(a, b)
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
}

[test(description = "prec_right and prec_nonassoc reach the tables through [bison]: 2^3^2 groups to the right, a < b < c is refused at the second <")]
def test_assoc(t : T?) {
    t |> equal(run_parser(@@assoc, "2^3^2"), "512")
    t |> equal(run_parser(@@assoc, "1+2^2+1"), "6")
    t |> equal(run_parser(@@assoc, "1<2"), "1")
    t |> equal(run_parser(@@assoc, "1+1<2^2"), "1")
    t |> equal(run_parser(@@assoc, "1<2<3"),
               "0 calc.txt:1:4: unexpected '<', expected one of: '+', '^', end of input")
}

enum ITok {
    IF = 1
    ELSE
    X
}

[flex]
def if_lex(var lx : FlexLexer) : bool {
    rule("if") {
        lx |> emit(ITok.IF)
    }
    rule("else") {
        lx |> emit(ITok.ELSE)
    }
    rule("x") {
        lx |> emit(ITok.X)
    }
    rule(" +") {
    }
}

// the dangling else: one shift/reduce conflict, declared with `expected = 1` and resolved by
// yacc's default shift, so the else binds to the inner if
[bison(tokens = ITok, lexer = if_lex, expected = 1)]
def ifs(var p : Parser) : string {
    rule("stmt", "IF stmt") <| $(i : FlexToken; s : string) => "if({s})"
    rule("stmt", "IF stmt ELSE stmt") <| $(i : FlexToken; a : string; e : FlexToken;
                                           b : string) => "if({a}, {b})"
    rule("stmt", "X") <| $() => "x"
}

[bison(tokens = ITok, lexer = if_lex, expected = 1, default_reduction = "consistent")]
def ifs_consistent(var p : Parser) : string {
    rule("stmt", "IF stmt") <| $(i : FlexToken; s : string) => "if({s})"
    rule("stmt", "IF stmt ELSE stmt") <| $(i : FlexToken; a : string; e : FlexToken;
                                           b : string) => "if({a}, {b})"
    rule("stmt", "X") <| $() => "x"
}

[bison(tokens = ITok, lexer = if_lex, expected = 1, default_reduction = "accepting")]
def ifs_accepting(var p : Parser) : string {
    rule("stmt", "IF stmt") <| $(i : FlexToken; s : string) => "if({s})"
    rule("stmt", "IF stmt ELSE stmt") <| $(i : FlexToken; a : string; e : FlexToken;
                                           b : string) => "if({a}, {b})"
    rule("stmt", "X") <| $() => "x"
}

//! `src` through the dangling-else parser `parse`: its tree, or the error after it
def private ifs_run(parse : function<(var p : Parser) : string>; src : string) : string {
    var p : Parser
    parser_open(p, src)
    let v = invoke(parse, p)
    return p.failed ? "{v}|{p.err}" : v
}

[test(description = "the calculator, the precedence grammar and the dangling else give the same value or tree, or the same error text, under most, consistent and accepting, on every input of their tests")]
def test_calc_same_under_every_value(t : T?) {
    let inputs <- ["1+2*3", "(1+2)*3", "2-3-4", "8/2/2", " 1.5 * (2 + 2) ", "1+", "1 2", "2*(3\n+)",
                   "1 + x", "(1", "1^2", "1@", "1#", "1+\n\n  ", "2*3"]
    for (src in inputs) {
        let most = run_parser(@@calc, src)
        t |> equal(run_parser(@@calc_consistent, src), most, src)
        t |> equal(run_parser(@@calc_accepting, src), most, src)
    }
    for (src in ["2^3^2", "1+2^2+1", "1<2", "1+1<2^2", "1<2<3", "1<", "<"]) {
        let most = run_parser(@@assoc, src)
        t |> equal(run_parser(@@assoc_consistent, src), most, src)
        t |> equal(run_parser(@@assoc_accepting, src), most, src)
    }
    for (src in ["if if x else x", "if x else if x else x", "if x else", "else", "if"]) {
        let most = ifs_run(@@ifs, src)
        t |> equal(ifs_run(@@ifs_consistent, src), most, src)
        t |> equal(ifs_run(@@ifs_accepting, src), most, src)
    }
}

//! a hand-written lexer's token: the fields the generated driver reads, `kind`, `line`, `col`, and a
//! value of its own
struct HandToken {
    kind : int
    line : int
    col : int
    value : int
}

//! a hand-written lexer, no dasFlex in it: the fields the generated driver reads, by name
struct HandLexer {
    src : array<int>                //!< the input's characters
    pos : int
    line : int
    col : int
    tok : HandToken
    failed : bool
    err : string
    file : string
}

struct HandParser : ParserStatus {
    lexer : HandLexer
}

enum HTok {
    NUM = 256
}

//! one token per call: a number with its value, or one of `+ * ( )`; `false` at the end, and on
//! any other byte with `failed` set
def hand_scan(var lx : HandLexer) : bool {
    while (lx.pos < length(lx.src) && lx.src[lx.pos] == ' ') {
        lx.pos++
        lx.col++
    }
    return false if (lx.pos >= length(lx.src))
    let c = lx.src[lx.pos]
    lx.tok = HandToken(kind = c, line = lx.line, col = lx.col)
    if (is_number(c)) {
        lx.tok.kind = int(HTok.NUM)
        while (lx.pos < length(lx.src) && is_number(lx.src[lx.pos])) {
            lx.tok.value = lx.tok.value * 10 + lx.src[lx.pos] - '0'
            lx.pos++
            lx.col++
        }
        return true
    }
    if (c != '+' && c != '*' && c != '(' && c != ')') {
        lx.failed = true
        lx.err = "{lx.line}:{lx.col}: no token starts with '{to_char(c)}'"
        return false
    }
    lx.pos++
    lx.col++
    return true
}

def hand_open(var p : HandParser; src : string) {
    p.lexer <- HandLexer(src <- [for (c in src); c], line = 1, col = 1, file = "hand.txt")
    p.failed = false
}

[bison(tokens = HTok, lexer = hand_scan)]
def hand_calc(var p : HandParser) : int {
    prec_left("+")
    prec_left("*")
    rule("e", "e '+' e") <| $(a, b : int) => a + b
    rule("e", "e '*' e") <| $(a, b : int) => a * b
    rule("e", "'(' e ')'")
    rule("e", "NUM") <| $(t : HandToken) => t.value
}

[test(description = "a hand-written lexer struct whose token has the driver's field names drives a [bison] grammar: its token type is the action's argument, and a refused token and the lexer's own error report as with dasFlex")]
def test_hand_lexer(t : T?) {
    var p : HandParser
    hand_open(p, "2 + 3 * (4 + 10)")
    t |> equal(hand_calc(p), 44)
    t |> success(!p.failed, p.err)
    hand_open(p, "2 +")
    t |> equal(hand_calc(p), 0)
    t |> equal(p.err, "hand.txt:1:4: unexpected end of input, expected one of: '(', NUM")
    hand_open(p, "2 3")
    hand_calc(p)
    t |> equal(p.err, "hand.txt:1:3: unexpected NUM, expected one of: '+', '*', end of input")
    hand_open(p, "2 + x")
    hand_calc(p)
    t |> equal(p.err, "1:5: no token starts with 'x'")
    t |> equal(p.line, 1)
    t |> equal(p.col, 5)
}

//! a module whose `[bison]` parser reads a hand-written lexer, its token `Token` holding `fields`
//! besides `line` and `col`
def private hand_module(fields : string) : string {
    return ("options gen2\nrequire bison/bison_macro\nenum Tok \{\n    NUM = 256\n\}\n"
        + "struct Token \{\n{fields}    line : int\n    col : int\n\}\n"
        + "struct Lexer \{\n    tok : Token\n    failed : bool\n    err : string\n    line : int\n"
        + "    col : int\n    file : string\n\}\n"
        + "struct HandParser : ParserStatus \{\n    lexer : Lexer\n\}\n"
        + "def scan(var lx : Lexer) : bool \{\n    return false\n\}\n"
        + "[bison(tokens = Tok, lexer = scan)]\ndef calc(var p : HandParser) : int \{\n"
        + "    rule(\"e\", \"NUM\") <| $(n : Token) => 1\n\}\n")
}

[test(description = "the lexer's token is a plain value: a token with an array field, or with a kind that is not an int, fails the compile at the [bison] function with the field named; a string field copies")]
def test_token_contract(t : T?) {
    let array_field = hand_module("    kind : int\n    payload : array<int>\n")
    let payload = compile_issues("tok_array.das", array_field)
    t |> has_issue(payload, "[bison] calc: the lexer's token type Token is not copyable (field payload); a token must be a plain value - keep arrays out of it")
    t |> has_issue(payload, "tok_array.das:")
    t |> success(find(payload, "can't push value") < 0, payload)
    let enum_kind = compile_issues("tok_enum.das", hand_module("    kind : Tok\n"))
    t |> has_issue(enum_kind, "[bison] calc: the lexer's token type Token has kind : Tok; the driver reads tok.kind as an int")
    t |> success(find(enum_kind, "30341") < 0, enum_kind)
    let string_field = hand_module("    kind : int\n    text : string\n")
    t |> equal(compile_issues("tok_string.das", string_field), "")
}

enum LateTok {
    NUM = 256
}

//! the parser, its lexer and its token are declared after this function: the macro sees them
//! unresolved, so the token contract goes unchecked and the driver compiles in inference
[bison(tokens = LateTok, lexer = late_scan)]
def late_sum(var p : LateParser) : int {
    rule("s", "NUM") <| $(t : LateToken) => t.value
    rule("s", "s NUM") <| $(a : int; t : LateToken) => a + t.value
}

struct LateToken {
    kind : int
    line : int
    col : int
    value : int
}

struct LateLexer {
    src : array<int>
    pos : int
    line : int
    col : int
    tok : LateToken
    failed : bool
    err : string
    file : string
}

struct LateParser : ParserStatus {
    lexer : LateLexer
}

//! one number per call, spaces between; `false` at the end
def late_scan(var lx : LateLexer) : bool {
    while (lx.pos < length(lx.src) && lx.src[lx.pos] == ' ') {
        lx.pos++
        lx.col++
    }
    return false if (lx.pos >= length(lx.src))
    lx.tok = LateToken(kind = int(LateTok.NUM), line = lx.line, col = lx.col)
    while (lx.pos < length(lx.src) && is_number(lx.src[lx.pos])) {
        lx.tok.value = lx.tok.value * 10 + lx.src[lx.pos] - '0'
        lx.pos++
        lx.col++
    }
    return true
}

[test(description = "a parser, lexer and token declared after the [bison] function compile and parse, the token contract left unchecked; the array-token variant declared after fails in inference with the builtin copy error")]
def test_declared_after(t : T?) {
    var p : LateParser
    p.lexer <- LateLexer(src <- [for (c in "1 20 300"); c], line = 1, col = 1)
    t |> equal(late_sum(p), 321)
    t |> success(!p.failed, p.err)
    let late = ("options gen2\nrequire bison/bison_macro\nenum Tok \{\n    NUM = 256\n\}\n"
        + "[bison(tokens = Tok, lexer = scan)]\ndef calc(var p : HandParser) : int \{\n"
        + "    rule(\"e\", \"NUM\") <| $(n : Token) => 1\n\}\n"
        + "struct Token \{\n    kind : int\n    payload : array<int>\n    line : int\n    col : int\n\}\n"
        + "struct Lexer \{\n    tok : Token\n    failed : bool\n    err : string\n    line : int\n"
        + "    col : int\n    file : string\n\}\n"
        + "struct HandParser : ParserStatus \{\n    lexer : Lexer\n\}\n"
        + "def scan(var lx : Lexer) : bool \{\n    return false\n\}\n")
    let issues = compile_issues("tok_late.das", late)
    t |> has_issue(issues, "error[30950]: this type can't be copied, Token& = Token&")
    t |> success(find(issues, "is not copyable") < 0, issues)
}

enum MTok {
    A = 1
    B
    C
    X
    Y
    Z
}

[flex]
def merged_lex(var lx : FlexLexer) : bool {
    rule("a") {
        lx |> emit(MTok.A)
    }
    rule("b") {
        lx |> emit(MTok.B)
    }
    rule("c") {
        lx |> emit(MTok.C)
    }
    rule("x") {
        lx |> emit(MTok.X)
    }
    rule("y") {
        lx |> emit(MTok.Y)
    }
    rule("z") {
        lx |> emit(MTok.Z)
    }
    rule(" +") {
    }
}

// LALR merges the states after `a c` and `b c`, so `E ::= C` reduces on both X and Y there
[bison(tokens = MTok, lexer = merged_lex)]
def merged(var p : Parser) : int {
    rule("S", "A E X") <| $() => 1
    rule("S", "B E Y") <| $() => 2
    rule("E", "C")
    rule("E", "C Z")
}

[test(description = "the [bison] expected set is the one of the stack the refused token was read on: the reduce a merged state runs on the doomed token does not drop a terminal valid when it was read")]
def test_expected_before_reduce(t : T?) {
    var p : Parser
    parser_open(p, "a c z x")
    t |> equal(merged(p), 1)
    parser_open(p, "a c y")
    merged(p)
    t |> equal(p.err, "1:5: unexpected Y, expected one of: X, Z")
}

enum STok : uint8 {
    NUM = 200u8
    NEG = 10u8
    END
}

[flex]
def small_lex(var lx : FlexLexer) : bool {
    rule("[0-9]+") {
        lx |> emit(STok.NUM)
    }
    rule("-") {
        lx |> emit(STok.NEG)
    }
    rule(";") {
        lx |> emit(STok.END)
    }
    rule(" +") {
    }
}

// a typed enum: its members' values are uint8 literals, END the one after NEG
[bison(tokens = STok, lexer = small_lex)]
def small(var p : Parser) : int {
    rule("s", "n END") <| $(v : int; e : FlexToken) => v
    rule("n", "NUM") <| $(t : FlexToken) => to_int(text(p.lexer, t))
    rule("n", "NEG n") <| $(m : FlexToken; v : int) => -v
}

[test(description = "a typed enum gives the token kinds: uint8 literals and the member after one are read as kinds")]
def test_typed_enum(t : T?) {
    var p : Parser
    parser_open(p, "- - 42 ;")
    t |> equal(small(p), 42)
    parser_open(p, "- 7")
    small(p)
    t |> equal(p.err, "1:4: unexpected end of input, expected one of: END")
}

def private dangling_else() : TextGrammar {
    let rules <- [TextRule(lhs = "stmt", rhs = "IF stmt"),
                  TextRule(lhs = "stmt", rhs = "IF stmt ELSE stmt"),
                  TextRule(lhs = "stmt", rhs = "X")]
    let precs : array<TextPrec>
    let tokens <- { "IF" => 1, "ELSE" => 2, "X" => 3 }
    return <- grammar_from_text(rules, precs, "", tokens)
}

[test(description = "the dangling else through [bison] shifts by default, binding else to the inner if; conflict_warning, on the report of the grammar ifs declares, names the conflict as bison -v does, and expected = 1 silences exactly it")]
def test_dangling_else(t : T?) {
    var p : Parser
    parser_open(p, "if if x else x")
    t |> equal(ifs(p), "if(if(x, x))")
    parser_open(p, "if x else if x else x")
    t |> equal(ifs(p), "if(x, if(x, x))")
    let g <- dangling_else()
    t |> equal(g.err, "")
    let res <- resolve_precedence(build_lalr(g.builder, g.root), g.builder)
    t |> equal(res.report.shift_reduce, 1)
    let cells = "State 4 conflicts: 1 shift/reduce\n    ELSE  shift, and go to state 5\n    ELSE  [reduce using rule 1 (stmt ::= IF stmt)]\n"
    t |> equal(conflict_warning("ifs", res.report),
               "[bison] ifs: 1 shift/reduce, 0 reduce/reduce conflicts, resolved by default:\n{cells}")
    t |> equal(conflict_mismatch("ifs", res.report, 1), "")
    t |> equal(conflict_mismatch("ifs", res.report, 0),
               "[bison] ifs: expected 0 shift/reduce conflicts, found 1:\n{cells}")
}

[test(description = "conflict_mismatch counts reduce/reduce conflicts apart, as bison does: expected matching the shift/reduce count still fails on a reduce/reduce one, and a missed count names both; conflict_warning names both counts")]
def test_warning_reduce_reduce(t : T?) {
    let rules <- [TextRule(lhs = "s", rhs = "a Y"), TextRule(lhs = "s", rhs = "b Y"),
                  TextRule(lhs = "s", rhs = "X Y"), TextRule(lhs = "a", rhs = "X"),
                  TextRule(lhs = "b", rhs = "X")]
    let precs : array<TextPrec>
    let g <- grammar_from_text(rules, precs, "", { "X" => 1, "Y" => 2 })
    t |> equal(g.err, "")
    let res <- resolve_precedence(build_lalr(g.builder, g.root), g.builder)
    t |> equal(res.report.shift_reduce, 1)
    t |> equal(res.report.reduce_reduce, 1)
    let rr = "expected 0 reduce/reduce conflicts, found 1"
    t |> success(starts_with(conflict_mismatch("mixed", res.report, 1),
                             "[bison] mixed: {rr}:\nState "))
    t |> success(starts_with(conflict_mismatch("mixed", res.report, 2),
                             "[bison] mixed: expected 2 shift/reduce conflicts, found 1; {rr}:\nState "))
    t |> success(starts_with(conflict_warning("mixed", res.report),
                             "[bison] mixed: 1 shift/reduce, 1 reduce/reduce conflicts, resolved by default:\nState "))
}

[test(description = "a right-hand side reads names, quoted characters with escapes and a trailing %prec, and names what is wrong with a bad one")]
def test_rhs_text(t : T?) {
    let r <- parse_rhs("expr '+' expr %prec UMINUS")
    t |> equal(length(r.syms), 3)
    t |> equal(r.syms[1].name, "'+'")
    t |> equal(r.syms[1].ch, '+')
    t |> equal(r.syms[0].ch, -1)
    t |> equal(r.prec, "UMINUS")
    t |> equal(parse_rhs("'\\'' '\\\\'").syms[0].ch, '\'')
    t |> equal(parse_rhs("'\\'' '\\\\'").syms[1].ch, '\\')
    let escapes <- parse_rhs("'\\n' '\\t' '\\r' '\\q'")
    t |> equal([for (x in escapes.syms); x.ch], ['\n', '\t', '\r', 'q'])
    t |> equal(parse_rhs("'-' e %prec '*'").prec, "'*'")
    t |> equal(parse_rhs("e %precedence").err,
               "unexpected '%' at offset 2: a symbol is a name or a quoted character")
    t |> equal(length(parse_rhs("").syms), 0)
    t |> equal(parse_rhs("a 'bc'").err,
               "a quoted character is one character between single quotes, at offset 2")
    for (bad in ["'''", "'\n'"]) {
        t |> equal(parse_rhs("a {bad}").err,
                   "a quoted character is one character between single quotes, at offset 2", bad)
    }
    t |> equal(parse_rhs("a %prec").err, "%prec needs a token name")
    t |> equal(parse_rhs("a %prec X b").err, "'b' after %prec X: %prec ends the right-hand side")
    t |> equal(parse_rhs("a + b").err,
               "unexpected '+' at offset 2: a symbol is a name or a quoted character")
}

[test(description = "a text grammar resolves names to rules, tokens and quoted bytes, keys terminals by kind, and refuses an unknown name, a kind two names share, and a root that is no rule")]
def test_text_grammar(t : T?) {
    let tokens <- { "NUM" => 256, "PLUS" => '+' }
    let precs : array<TextPrec>
    let ok <- grammar_from_text(
                                [TextRule(lhs = "e", rhs = "e '-' NUM"),
                                 TextRule(lhs = "e", rhs = "NUM")], precs, "", tokens)
    t |> equal(ok.err, "")
    t |> equal(ok.term_kinds, ['-', 256])
    t |> equal(ok.root, 0)
    let unknown <- grammar_from_text([TextRule(lhs = "e", rhs = "e NAME")], precs, "", tokens)
    t |> equal(unknown.err, "'NAME' is neither a rule nor a token")
    t |> equal(unknown.err_rule, 0)
    let same_kind <- grammar_from_text(
                                       [TextRule(lhs = "e", rhs = "NUM"),
                                        TextRule(lhs = "e", rhs = "e PLUS '+'")], precs, "", tokens)
    t |> equal(same_kind.err, "'+' and PLUS are the same token kind 43")
    t |> equal(same_kind.err_rule, 1)
    let prec_kind <- grammar_from_text([TextRule(lhs = "e", rhs = "NUM")],
                                       [
                                        TextPrec(assoc = PrecAssoc.left,
                                                 names <- ["NUM", "PLUS", "+"])], "", tokens)
    t |> equal(prec_kind.err, "'+' and PLUS are the same token kind 43")
    t |> equal(prec_kind.err_prec, 0)
    t |> equal(prec_kind.err_rule, -1)
    let no_root <- grammar_from_text([TextRule(lhs = "e", rhs = "NUM")], precs, "f", tokens)
    t |> equal(no_root.err, "root 'f' is not a rule")
    let uminus <- grammar_from_text(
                                    [TextRule(lhs = "e", rhs = "'-' e %prec UMINUS"),
                                     TextRule(lhs = "e", rhs = "NUM")],
                                    [TextPrec(assoc = PrecAssoc.left, names <- ["-"]),
                                     TextPrec(assoc = PrecAssoc.right, names <- ["UMINUS"])],
                                    "", tokens)
    t |> equal(uminus.err, "")
    t |> equal(uminus.builder.prec_prods[0], uminus.builder.term_index?["UMINUS"] ?? -2)
    t |> equal(uminus.term_kinds[uminus.builder.term_index?["UMINUS"] ?? 0], -1)
}

[test(description = "a bare backslash or quote as a precedence argument is the token a right-hand side writes quoted and escaped, not a second name for its kind")]
def test_prec_escapes(t : T?) {
    let tokens <- { "NUM" => 256 }
    let rules <- [TextRule(lhs = "e", rhs = "e '\\\\' e"), TextRule(lhs = "e", rhs = "e '\\'' e"),
                  TextRule(lhs = "e", rhs = "NUM")]
    let g <- grammar_from_text(rules, [TextPrec(assoc = PrecAssoc.left, names <- ["\\", "'"])], "",
                               tokens)
    t |> equal(g.err, "")
    t |> equal(g.term_kinds, ['\\', '\'', 256])
    t |> equal(g.builder.prec_terms[0].x, 1)
    t |> equal(g.builder.prec_terms[1].x, 1)
}

var private g_seen : array<string>

enum LTok {
    WORD = 1
}

[flex]
def list_lex(var lx : FlexLexer) : bool {
    rule("[a-z]+") {
        lx |> emit(LTok.WORD)
    }
    rule("[;]") {
        lx |> emit(';')
    }
    rule(" +") {
    }
}

// `items` yields no value: its actions return nothing and run for their effect, and the root's
// action takes no value from it
[bison(tokens = LTok, lexer = list_lex)]
def words(var p : Parser) : int {
    rule("doc", "items ';'") <| $() => length(g_seen)
    rule("items", "items WORD") <| $(w : FlexToken) {
        g_seen |> push(text(p.lexer, w))
    }
    rule("items", "")
}

[test(description = "a rule whose actions return nothing yields no value: it carries nothing on the stack, its actions run in reduce order, and an epsilon production needs no action")]
def test_void_rule(t : T?) {
    g_seen |> clear()
    var p : Parser
    parser_open(p, "a bc d ;")
    t |> equal(words(p), 3)
    t |> equal(g_seen, ["a", "bc", "d"])
}

enum JTok {
    STRING = 256
    NUMBER = 257
    TRUE = 258
    FALSE = 259
    NULL = 260
}

[flex]
def json_lex(var lx : FlexLexer) : bool {
    rule("[ \\t\\r\\n]+") {
    }
    rule("[\\\{\\\}\\[\\]:,]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("true") {
        lx |> emit(JTok.TRUE)
    }
    rule("false") {
        lx |> emit(JTok.FALSE)
    }
    rule("null") {
        lx |> emit(JTok.NULL)
    }
    rule("-?(0|[1-9][0-9]*)(\\.[0-9]+)?([eE][+-]?[0-9]+)?") {
        lx |> emit(JTok.NUMBER)
    }
    rule("\"([^\"\\\\]|\\\\.)*\"") {
        lx |> emit(JTok.STRING)
    }
}

enum JKind {
    null_value
    boolean
    number
    str
    arr
    obj
}

//! a JSON value: `items` holds an array's elements or an object's values, `keys` the object's keys
struct JNode {
    kind : JKind
    flag : bool
    num : double
    str : string
    keys : array<string>
    items : array<JNode?>
}

def private unquote(s : string) : string => slice(s, 1, length(s) - 1)

[bison(tokens = JTok, lexer = json_lex)]
def json(var p : Parser) : JNode? {
    rule("value", "object")
    rule("value", "array")
    rule("value", "STRING") <| $(t : FlexToken) => new JNode(kind = JKind.str,
                                                             str = unquote(text(p.lexer, t)))
    rule("value", "NUMBER") <| $(t : FlexToken) => new JNode(kind = JKind.number,
                                                             num = to_double(text(p.lexer, t)))
    rule("value", "TRUE") <| $() => new JNode(kind = JKind.boolean, flag = true)
    rule("value", "FALSE") <| $() => new JNode(kind = JKind.boolean)
    rule("value", "NULL") <| $() => new JNode(kind = JKind.null_value)
    rule("object", "'\{' '\}'") <| $() => new JNode(kind = JKind.obj)
    rule("object", "'\{' members '\}'") <| $(m : JNode?) => m
    rule("members", "STRING ':' value") <| $(k : FlexToken; v : JNode?) {
        var o = new JNode(kind = JKind.obj)
        o.keys |> push(unquote(text(p.lexer, k)))
        o.items |> push(v)
        return o
    }
    rule("members", "members ',' STRING ':' value") <| $(o : JNode?; k : FlexToken; v : JNode?) {
        o.keys |> push(unquote(text(p.lexer, k)))
        o.items |> push(v)
        return o
    }
    rule("array", "'[' ']'") <| $() => new JNode(kind = JKind.arr)
    rule("array", "'[' elements ']'") <| $(a : JNode?) => a
    rule("elements", "value") <| $(v : JNode?) {
        var a = new JNode(kind = JKind.arr)
        a.items |> push(v)
        return a
    }
    rule("elements", "elements ',' value") <| $(a : JNode?; v : JNode?) {
        a.items |> push(v)
        return a
    }
}

// a node back as compact JSON-like text, numbers as daslang prints a double
def private show(n : JNode?) : string {
    if (n.kind == JKind.obj) {
        let pairs <- [for (k, v in n.keys, n.items); k + ":" + show(v)]
        return "\{" + join(pairs, ",") + "\}"
    } elif (n.kind == JKind.arr) {
        let elems <- [for (v in n.items); show(v)]
        return "[" + join(elems, ",") + "]"
    } elif (n.kind == JKind.str) {
        return "\"{n.str}\""
    } elif (n.kind == JKind.number) {
        return "{n.num}"
    } elif (n.kind == JKind.boolean) {
        return n.flag ? "true" : "false"
    }
    return "null"
}

let private JSON_DOC = "\{
    \"name\": \"dasBison\",
    \"version\": 3,
    \"big\": 1.5e3,
    \"stable\": false,
    \"license\": null,
    \"tags\": [\"parser\", \"lalr\", \"daslang\"],
    \"empty_list\": [],
    \"empty_map\": \{\},
    \"author\": \{
        \"name\": \"lookibed\",
        \"active\": true
    \},
    \"matrix\": [
        [1, 2],
        [3, 4]
    ],
    \"nested\": [\{\"a\": [\{\}]\}],
    \"last\": \"end\"
\}"

[test(description = "a JSON grammar through [bison] builds a tree of a type the test defines from a 20-line document: pass-through rules, list rules that grow a node, empty containers")]
def test_json(t : T?) {
    t |> equal(length(split(JSON_DOC, "\n")), 20)
    var p : Parser
    parser_open(p, JSON_DOC, "doc.json")
    let root = json(p)
    t |> equal(p.err, "")
    t |> success(!p.failed)
    t |> equal(show(root), "\{name:\"dasBison\",version:3,big:1500,stable:false,license:null,tags:[\"parser\",\"lalr\",\"daslang\"],empty_list:[],empty_map:\{\},author:\{name:\"lookibed\",active:true\},matrix:[[1,2],[3,4]],nested:[\{a:[\{\}]\}],last:\"end\"\}")
    parser_open(p, "[1, -0.25, \"two\", [true, null]]")
    t |> equal(show(json(p)), "[1,-0.25,\"two\",[true,null]]")
}

[test(description = "a malformed JSON document fails at the refused token's line and column with the expected set, and the parser returns the default value")]
def test_json_errors(t : T?) {
    var p : Parser
    let missing_comma = replace(JSON_DOC, "\"active\": true", "\"active\": true \"extra\": 1")
    parser_open(p, missing_comma, "doc.json")
    t |> success(json(p) == null)
    t |> equal(p.err, "doc.json:12:24: unexpected STRING, expected one of: '\}', ','")
    parser_open(p, "\{\"a\": [1, 2,]\}", "short.json")
    t |> success(json(p) == null)
    t |> equal(p.err, "short.json:1:13: unexpected ']', expected one of: STRING, NUMBER, TRUE, FALSE, NULL, '\{', '['")
    parser_open(p, "[1, 2", "cut.json")
    json(p)
    t |> equal(p.err, "cut.json:1:6: unexpected end of input, expected one of: ',', ']'")
    parser_open(p, "\{\"k\" 1\}", "")
    json(p)
    t |> equal(p.err, "1:6: unexpected NUMBER, expected one of: ':'")
}

//! a module under the style lint, complexity limit 5, with a `[bison]` grammar of `rules`
def private linted_module(rules : string) : string {
    return ("options gen2\noptions _cyclomatic_complexity = 5\nrequire daslib/style_lint\n"
        + "require flex/flex_macro\nrequire bison/bison_macro\n"
        + "enum E \{\n    NUM = 256\n\}\n[flex]\ndef lx(var lx : FlexLexer) : bool \{\n"
        + "    rule(\"[0-9]+\") \{\n        lx |> emit(E.NUM)\n    \}\n\}\n"
        + "[bison(tokens = E, lexer = lx)]\ndef calc(var p : Parser) : int \{\n{rules}\}\n")
}

[test(description = "the style lint reads an action as the user's code: an action past the complexity limit is reported at its rule, the driver around it is not")]
def test_action_is_linted(t : T?) {
    let branchy = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) \{\n        let v = length(text(p.lexer, n))\n"
        + "        if (v == 1) return 1\n        if (v == 2) return 2\n        if (v == 3) return 3\n"
        + "        if (v == 4) return 4\n        if (v == 5) return 5\n        return v\n    \}\n")
    let issues = compile_issues("lint1.das", linted_module(branchy))
    t |> has_issue(issues, "STYLE037: function 'calc`bison`act`0' has cyclomatic complexity 6")
    t |> has_issue(issues, "lint1.das:17:")
    t |> equal(count(issues, "STYLE037"), 1)
    let plain = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => length(text(p.lexer, n))\n"
    t |> equal(compile_issues("lint2.das", linted_module(plain)), "")
}

[test(description = "a grammar that names no token fails the compile at its first rule, not at the empty kind map")]
def test_no_token(t : T?) {
    let issues = compile_issues("notok.das", linted_module("    rule(\"e\", \"\") <| $() => 1\n"))
    t |> has_issue(issues, "the grammar names no token")
    t |> has_issue(issues, "notok.das:17:")
    t |> success(find(issues, "dimension") < 0, issues)
}

//! a module with a NUM lexer and a `[bison(tokens = Tok)]` grammar over `NUM`, after `head`
def private tok_module(head : string) : string {
    return ("options gen2\nrequire flex/flex_macro\nrequire bison/bison_macro\n{head}"
        + "[flex]\ndef lx(var lx : FlexLexer) : bool \{\n    rule(\"[0-9]+\") \{\n        lx |> emit(256)\n    \}\n\}\n"
        + "[bison(tokens = Tok, lexer = lx)]\ndef calc(var p : Parser) : int \{\n"
        + "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n\}\n")
}

[test(description = "the token enum is the one the module sees: a loaded enum no require reaches is unknown, two required modules that both declare it are ambiguous, the module's own wins")]
def test_token_enum_visibility(t : T?) {
    let tok1 = (name = "tok1.das",
                text = "options gen2\nmodule tok1 public\nenum Tok \{\n    NUM = 256\n\}\n")
    let tok2 = (name = "tok2.das",
                text = "options gen2\nmodule tok2 public\nenum Tok \{\n    NUM = 256\n\}\n")
    let unseen = replace(tok_module(""), "tokens = Tok", "tokens = PrecAssoc")
    t |> has_issue(compile_issues("vis1.das", unseen),
                   "tokens = PrecAssoc: no such enum the module sees")
    t |> equal(compile_issues("vis2.das", tok_module("require tok1\n"), [tok1, tok2]), "")
    let both = compile_issues("vis3.das", tok_module("require tok1\nrequire tok2\n"), [tok1, tok2])
    t |> has_issue(both, "tokens = Tok: ambiguous, an enum of tok")
    let own = "require tok1\nrequire tok2\nenum Tok \{\n    NUM = 256\n\}\n"
    t |> equal(compile_issues("vis4.das", tok_module(own), [tok1, tok2]), "")
}

[test(description = "root takes one rule name literal, once; a rule that derives no terminal string fails at its line")]
def test_root_and_structure(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let variable = replace(tok_module(tok), "    rule(\"e\"",
                           "    root(\"e\" + \"\")\n    rule(\"e\"")
    let named = compile_issues("root1.das", variable)
    t |> has_issue(named, "root takes a rule name literal: root(\"rule\")")
    t |> has_issue(named, "root1.das:15:")
    let twice = replace(tok_module(tok), "    rule(\"e\"",
                        "    root(\"e\")\n    root(\"e\")\n    rule(\"e\"")
    let again = compile_issues("root2.das", twice)
    t |> has_issue(again, "root is named once; root(\"e\") came first")
    t |> has_issue(again, "root2.das:16:")
    let loop = replace(tok_module(tok), "<| $(n : FlexToken) => 1", "<| $(n : FlexToken) => 1\n    rule(\"e\", \"e x\")\n    rule(\"x\", \"x NUM\")")
    let dead = compile_issues("dead.das", loop)
    t |> has_issue(dead, "rule 'x' derives no terminal string")
    t |> has_issue(dead, "dead.das:17:")
}

[test(description = "expected = N takes an int of 0 or more: a string or a negative count fails the compile")]
def test_expected_arg(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let why = "[bison] expected = N takes the number of shift/reduce conflicts, an int of 0 or more"
    for (arg in ["\"1\"", "-1"]) {
        let src = replace(tok_module(tok), "lexer = lx)", "lexer = lx, expected = {arg})")
        t |> has_issue(compile_issues("expected.das", src), why)
    }
    let zero = replace(tok_module(tok), "lexer = lx)", "lexer = lx, expected = 0)")
    t |> equal(compile_issues("expected0.das", zero), "")
}

[test(description = "stack_reserve = N takes an int above 0: a string, 0 or a negative count fails the compile")]
def test_stack_reserve_arg(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let why = "[bison] stack_reserve = N reserves every driver stack to N entries when the context starts, an int above 0"
    for (arg in ["\"8\"", "0", "-1"]) {
        let src = replace(tok_module(tok), "lexer = lx)", "lexer = lx, stack_reserve = {arg})")
        t |> has_issue(compile_issues("reserve.das", src), why)
    }
    let one = replace(tok_module(tok), "lexer = lx)", "lexer = lx, stack_reserve = 1)")
    t |> equal(compile_issues("reserve1.das", one), "")
}

[test(description = "default_reduction takes bison's lr.default-reduction values: most, consistent and accepting compile, any other value or a non-string fails the compile")]
def test_default_reduction_arg(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let why = "[bison] default_reduction is bison's lr.default-reduction: \"most\", \"consistent\" or \"accepting\""
    for (arg in ["\"all\"", "1", "\"Most\""]) {
        let src = replace(tok_module(tok), "lexer = lx)", "lexer = lx, default_reduction = {arg})")
        t |> has_issue(compile_issues("dr_bad.das", src), why)
    }
    for (arg in ["most", "consistent", "accepting"]) {
        let src = replace(tok_module(tok), "lexer = lx)", "lexer = lx, default_reduction = \"{arg}\")")
        t |> equal(compile_issues("dr_{arg}.das", src), "")
    }
}

[test(description = "builder takes lalr and dasLR1 and builder_check a bool: any other value fails the compile naming what is taken, unless another argument is wrong too; each value compiles, both builders agreeing under every default_reduction")]
def test_builder_args(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let names = "[bison] builder names what builds the tables: \"lalr\" or \"dasLR1\""
    let flag = "[bison] builder_check = true builds the tables with both builders and compares them, a bool"
    for (args, why in ["builder = \"dasLR\"", "builder = \"\"", "builder = 1", "builder", "builder_check = 1", "builder_check = \"true\"", "builder = \"x\", expected = -1"],
                      [names, names, names, names, flag, flag, "[bison] expected = N takes"]) {
        t |> has_issue(compile_issues("by_bad.das", replace(tok_module(tok), "lexer = lx)", "lexer = lx, {args})")), why)
    }
    for (args in ["builder = \"lalr\"", "builder = \"dasLR1\"", "builder_check = false", "builder_check = true", "builder = \"dasLR1\", builder_check = true",
                  "default_reduction = \"most\", builder_check = true", "default_reduction = \"consistent\", builder_check = true",
                  "default_reduction = \"accepting\", builder_check = true"]) {
        var issues = ""
        let hits = logged_hits("builder_check") $ {
            issues = compile_issues("by_good.das", replace(tok_module(tok), "lexer = lx)", "lexer = lx, {args})"))
        }
        t |> equal(issues, "", args)
        t |> equal(hits, 0, args)
    }
}

//! a module with the dangling else, `[bison(tokens = Tok, lexer = lx{args})]` on line 19 and its
//! function on line 20, after `line4` on line 4
def private dangling_module(line4, args : string) : string {
    return ("options gen2\nrequire flex/flex_macro\nrequire bison/bison_macro\n{line4}\n"
        + "enum Tok \{\n    IF = 1\n    ELSE\n    X\n\}\n"
        + "[flex]\ndef lx(var lx : FlexLexer) : bool \{\n    rule(\"if\") \{\n        lx |> emit(Tok.IF)\n    \}\n"
        + "    rule(\"x\") \{\n        lx |> emit(Tok.X)\n    \}\n\}\n"
        + "[bison(tokens = Tok, lexer = lx{args})]\ndef ifs(var p : Parser) : int \{\n"
        + "    rule(\"s\", \"IF s\") <| $(i : FlexToken; s : int) => s\n"
        + "    rule(\"s\", \"IF s ELSE s\") <| $(i : FlexToken; a : int; e : FlexToken; b : int) => a + b\n"
        + "    rule(\"s\", \"X\") <| $(x : FlexToken) => 1\n\}\n")
}

[test(description = "expected = N that misses the grammar's conflicts fails the compile at the [bison] function with bison's counts, the reduce/reduce one apart, and the cells; expected = N that names them compiles clean")]
def test_expected_mismatch(t : T?) {
    t |> equal(compile_issues("expect1.das", dangling_module("", ", expected = 1")), "")
    let cells = "State 4 conflicts: 1 shift/reduce\n    ELSE  shift, and go to state 5\n    ELSE  [reduce using rule 1 (s ::= IF s)]"
    let zero = compile_issues("expect0.das", dangling_module("", ", expected = 0"))
    t |> has_issue(zero, "[bison] ifs: expected 0 shift/reduce conflicts, found 1:\n{cells}")
    t |> has_issue(zero, "expect0.das:20:")
    let two = compile_issues("expect2.das", dangling_module("", ", expected = 2"))
    t |> has_issue(two, "[bison] ifs: expected 2 shift/reduce conflicts, found 1:\n")
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let none = replace(tok_module(tok), "lexer = lx)", "lexer = lx, expected = 1)")
    let clean = compile_issues("expect_none.das", none)
    t |> has_issue(clean, "[bison] calc: expected 1 shift/reduce conflicts, found 0")
    t |> success(find(clean, "found 0:") < 0, clean)
    let rr = ("    rule(\"s\", \"a NUM\") <| $(a : int; n : FlexToken) => a\n"
        + "    rule(\"s\", \"b NUM\") <| $(b : int; n : FlexToken) => b\n"
        + "    rule(\"a\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    rule(\"b\", \"NUM\") <| $(n : FlexToken) => 2\n")
    let rr_src = replace(bison_module(tok, rr), "lexer = lx)", "lexer = lx, expected = 0)")
    t |> has_issue(compile_issues("expect_rr.das", rr_src),
                   "[bison] calc: expected 0 reduce/reduce conflicts, found 1:\nState ")
}

//! the module of a grammar with one reduce/reduce conflict and no shift/reduce one, `args` added to
//! its annotation
def private rr_module(args : string) : string {
    let rr = ("    rule(\"s\", \"a NUM\") <| $(a : int; n : FlexToken) => a\n"
        + "    rule(\"s\", \"b NUM\") <| $(b : int; n : FlexToken) => b\n"
        + "    rule(\"a\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    rule(\"b\", \"NUM\") <| $(n : FlexToken) => 2\n")
    return replace(bison_module(TOK_ENUM, rr), "lexer = lx)", "lexer = lx{args})")
}

[test(description = "expected_rr = N is bison's %expect-rr: a grammar with one reduce/reduce conflict compiles clean at 1, alone or beside expected = 0, and fails the compile at 0 and at 2 with the count and the cells; a negative or non-int count fails the compile")]
def test_expected_rr(t : T?) {
    t |> equal(compile_issues("rr1.das", rr_module(", expected_rr = 1")), "")
    t |> equal(compile_issues("rr1sr.das", rr_module(", expected = 0, expected_rr = 1")), "")
    t |> has_issue(compile_issues("rr0.das", rr_module(", expected_rr = 0")),
                   "[bison] calc: expected 0 reduce/reduce conflicts, found 1:\nState ")
    t |> has_issue(compile_issues("rr2.das", rr_module(", expected_rr = 2")),
                   "[bison] calc: expected 2 reduce/reduce conflicts, found 1:\nState ")
    let why = "[bison] expected_rr = N takes the number of reduce/reduce conflicts, an int of 0 or more"
    for (arg in ["\"1\"", "-1"]) {
        t |> has_issue(compile_issues("rr_bad.das", rr_module(", expected_rr = {arg}")), why)
    }
}

[test(description = "conflict_mismatch with expected_rr checks each count against its own number: the reduce/reduce one against expected_rr, the shift/reduce one only when expected is given")]
def test_mismatch_expected_rr(t : T?) {
    let report = PrecReport(shift_reduce = 1, reduce_reduce = 2)
    t |> equal(conflict_mismatch("g", report, -1, 2), "")
    t |> equal(conflict_mismatch("g", report, 1, 2), "")
    t |> equal(conflict_mismatch("g", report, 0, 2), "[bison] g: expected 0 shift/reduce conflicts, found 1")
    t |> equal(conflict_mismatch("g", report, -1, 1), "[bison] g: expected 1 reduce/reduce conflicts, found 2")
    t |> equal(conflict_mismatch("g", report, 1), "[bison] g: expected 0 reduce/reduce conflicts, found 2")
}

//! the debug agent category `LogCapture` is installed under
let private LOG_CAPTURE = "bison_macro_tests_log"

//! the `[bison]` lines `to_log` wrote while the agent was installed, kept in the agent's context
var private captured : array<string>

//! keeps every `[bison]` log line, from any context, and holds it back from the output
class private LogCapture : DapiDebugAgent {
    def override onLog(context : Context?; at : LineInfo const?; level : int; text : string#) : bool {
        return false if (find(text, "[bison]") < 0)
        captured |> push(clone_string(text))
        return true
    }
}

//! the agent context's setup: `fork_debug_agent_context` runs it there
def setup_log_capture(_ctx : Context) {
    install_new_debug_agent(new LogCapture(), LOG_CAPTURE)
}

//! run in the agent's context: how many captured lines hold `needle`
[export, pinvoke]
def captured_hits(needle : string; var hits : int?) {
    *hits = 0
    for (line in captured) {
        *hits += find(line, needle) >= 0 ? 1 : 0
    }
}

//! how many `[bison]` log lines `blk`'s compiles wrote that hold `needle`
def private logged_hits(needle : string; blk : block) : int {
    fork_debug_agent_context(@@setup_log_capture)
    invoke(blk)
    var hits = 0
    unsafe {
        invoke_in_context(get_debug_agent_context(LOG_CAPTURE), "captured_hits", needle, addr(hits))
    }
    delete_debug_agent_context(LOG_CAPTURE)
    return hits
}

//! `unroll` over a run-time range: only a lint runner's compile takes it, so a module that ends
//! with it compiles clean only the way the runner compiles
let private LINT_ONLY = "def spin(n : int) \{\n    unroll() $ \{\n        for (i in range(n)) \{\n            pass\n        \}\n    \}\n\}\n"

[test(description = "a conflict left without expected is a warning the style lint's way: a module that requires daslib/style_lint gets it as a style warning at the [bison] function; a plain compile, a lint runner's compile and a module whose helper alone requires style_lint stay clean and log it")]
def test_conflict_warning_paths(t : T?) {
    let warning = "[bison] ifs: 1 shift/reduce, 0 reduce/reduce conflicts, resolved by default:\nState 4 conflicts: 1 shift/reduce\n"
    let linted = compile_issues("warn_lint.das", dangling_module("require daslib/style_lint", ""))
    t |> has_issue(linted, warning)
    t |> has_issue(linted, "warn_lint.das:20:")
    t |> has_issue(linted, "31209")
    let none : array<VirtualFile>
    let helper = [(name = "warn_helper.das",
                   text = "options gen2\nmodule warn_helper public\nrequire daslib/style_lint\ndef helper_one() : int => 1\n")]
    for (f in ["warn_plain.das", "warn_runner.das", "warn_private.das"]) {
        var issues = ""
        let hits = logged_hits("{f}:20: {warning}") $ {
            if (f == "warn_plain.das") {
                issues = compile_issues(f, dangling_module("", ""))
            } elif (f == "warn_runner.das") {
                issues = compile_issues(f, dangling_module("require daslib/unroll", "") + LINT_ONLY, none, true)
            } else {
                issues = compile_issues(f, dangling_module("require warn_helper", ""), helper)
            }
        }
        t |> equal(issues, "")
        t |> equal(hits, 1)
    }
}

[test(description = "a grammar with no shift/reduce conflict and one reduce/reduce conflict, left without expected, still warns: the log line names both counts")]
def test_conflict_warning_reduce_reduce_only(t : T?) {
    let body = ("    rule(\"A\", \"B\") <| $(b : int) => b\n"
        + "    rule(\"S\", \"B\") <| $(b : int) => b\n"
        + "    rule(\"B\", \"A\")\n"
        + "    rule(\"B\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    root(\"S\")\n")
    var issues = ""
    let hits = logged_hits("warn_rr.das:14: [bison] calc: 0 shift/reduce, 1 reduce/reduce conflicts, resolved by default:\nState ") $ {
        issues = compile_issues("warn_rr.das", grammar_module(body))
    }
    t |> equal(issues, "")
    t |> equal(hits, 1)
}

[test(description = "builder_check logs a cell whose reduces the two builders order differently and a first_conflict they word differently, by state and symbol, under either builder: the compile stays clean, in a module that requires daslib/style_lint too; without it nothing is logged")]
def test_builder_check_notes(t : T?) {
    let body = ("    rule(\"A\", \"B\") <| $(b : int) => b\n    rule(\"S\", \"B\") <| $(b : int) => b\n"
        + "    rule(\"B\", \"A\")\n    rule(\"B\", \"NUM\") <| $(n : FlexToken) => 1\n    root(\"S\")\n")
    let at = "notes.das:14: [bison] calc: builder_check: note: "
    let cell = "{at}state 2 on <end>: build_lalr has reduce S ::= B | reduce A ::= B, the dasLR1 core has reduce A ::= B | reduce S ::= B; the same actions in another order"
    let first = "{at}the first conflict: build_lalr has 'reduce/reduce conflict in state 2 on <end>: reduce A ::= B', the dasLR1 core has 'reduce/reduce conflict in state 2 on <end>: reduce S ::= B'"
    let checked = ", builder_check = true"
    for (args, needle, want in [checked, checked, "{checked}, builder = \"dasLR1\"", "{checked}, builder = \"dasLR1\"", "", ", builder = \"dasLR1\""],
                               [cell, first, cell, first, "note: ", "note: "], [1, 1, 1, 1, 0, 0]) {
        for (head in ["", "require daslib/style_lint "]) {
            let src = replace(grammar_module(body), "lexer = lx)", "lexer = lx, expected_rr = 1{args})")
            var issues = ""
            let hits = logged_hits(needle) $ {
                issues = compile_issues("notes.das", replace(src, "require flex/flex_macro", "{head}; require flex/flex_macro"))
            }
            t |> equal(issues, "", "{head}{args}")
            t |> equal(hits, want, "{head}{args}: {needle}")
        }
    }
}

[test(description = "the macro builds in daslang's default stack: bison_macro.das sets no stack of its own, and a grammar with a reduce/reduce conflict and one of 200 empty rules in a row compile under either builder, with builder_check and without")]
def test_macro_in_default_stack(t : T?) {
    let source = fread(path_join(dir_name(get_this_module_dir()), "bison/bison_macro.das"))
    t |> success(find(source, "module bison_macro") >= 0, "bison_macro.das is read")
    let own <- [for (l in split(source, "\n")); l; where starts_with(l, "options") && find(l, "stack") >= 0]
    t |> equal(join(own, "\n"), "")
    let body = ("    rule(\"A\", \"B\") <| $(b : int) => b\n    rule(\"S\", \"B\") <| $(b : int) => b\n"
        + "    rule(\"B\", \"A\")\n    rule(\"B\", \"NUM\") <| $(n : FlexToken) => 1\n    root(\"S\")\n")
    let row = join([for (i in range(200)); "n{i}"], " ")
    let wide = ("    rule(\"s\", \"{row}\") <| $() => 1\n    rule(\"s\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + join([for (i in range(200)); "    rule(\"n{i}\", \"\")\n"], "") + "    root(\"s\")\n")
    for (args in ["", ", builder = \"dasLR1\"", ", builder_check = true", ", builder = \"dasLR1\", builder_check = true"]) {
        for (rules, conflicts in [body, wide], [1, 0]) {
            let src = replace(grammar_module(rules), "lexer = lx)", "lexer = lx, expected_rr = {conflicts}{args})")
            t |> equal(compile_issues("stack.das", src), "", "{conflicts} conflicts{args}")
        }
    }
}

[test(description = "builder_check over a grammar that names no token compares the builders and logs nothing, under either builder, and the compile fails as without it; two empty rules that reduce in one state are logged as notes")]
def test_builder_check_without_terminals(t : T?) {
    for (args in [", builder_check = true", ", builder = \"dasLR1\", builder_check = true", ""]) {
        let src = replace(grammar_module("    rule(\"e\", \"\") <| $() => 1\n"), "lexer = lx)", "lexer = lx{args})")
        var issues = ""
        let hits = logged_hits("[bison] calc: builder_check") $ {
            issues = compile_issues("none.das", src)
        }
        t |> has_issue(issues, "the grammar names no token")
        t |> equal(hits, 0, args)
    }
    let two = ("    rule(\"a\", \"\") <| $() => 1\n    rule(\"b\", \"\") <| $() => 2\n"
        + "    rule(\"s\", \"b\") <| $(v : int) => v\n    rule(\"s\", \"a\") <| $(v : int) => v\n    root(\"s\")\n")
    for (needle in ["state 0 on <end>: build_lalr has reduce b ::= | reduce a ::=, the dasLR1 core has reduce a ::= | reduce b ::=",
                    "the first conflict: "]) {
        var issues = ""
        let hits = logged_hits("[bison] calc: builder_check: note: {needle}") $ {
            issues = compile_issues("two.das", replace(grammar_module(two), "lexer = lx)", "lexer = lx, builder_check = true)"))
        }
        t |> has_issue(issues, "the grammar names no token")
        t |> equal(hits, 1, needle)
    }
}

[test(description = "over a damaged copy of the pinned core, in a process of its own: builder = dasLR1 takes the core's answer and the default does not, and builder_check fails the compile at the [bison] function under either, with the first differing state and symbol or both refusals, on a grammar that names no token too", timeout = 300)]
def test_builder_check_fails(t : T?) {
    let raw <- get_command_line_arguments()
    var inscope args <- [get_host_binary(), "-no-module-cache", "-dasroot", get_das_root()]
    for (i in range(length(raw) - 1)) {
        break if (raw[i] == "--")
        if (raw[i] == "-load_module") {
            args |> push(raw[i])
            args |> push(raw[i + 1])
        }
    }
    args |> push(path_join(get_this_module_dir(), "_damaged_core.das"))
    let env : array<string>
    var output : string
    let rc = run_and_capture(args, test_temp_dir(), env, output, 200.0)
    t |> equal(rc, 0, output)
    let text = "rule 'e' derives no terminal string"
    let state = "damaged.das:14:4|[bison] calc: builder_check: state 0 after rule <start>: build_lalr has state -1, the dasLR1 core has state -2"
    let refusal = "damaged.das:14:4|[bison] calc: builder_check: the refusal: build_lalr has '{text}' about rule 'e', the dasLR1 core has '{text} (damaged)' about rule 'e'"
    let by_core = ", builder = \"dasLR1\""
    let check = ", builder_check = true"
    for (line, want in ["built", "built{by_core}", "built{check}", "built{by_core}{check}", "refused", "refused{by_core}", "refused{check}", "refused{by_core}{check}",
                        "tokenless{by_core}", "tokenless{check}", "tokenless{by_core}{check}"],
                       ["", "", state, state, "damaged.das:15:4|[bison] {text} damaged.das", "damaged.das:15:4|[bison] {text} (damaged)", refusal, refusal,
                        "the grammar names no token", state, state]) {
        var inscope found <- [for (l in split(output, "\n")); slice(l, length(line) + 2); where starts_with(l, "{line}: ")]
        t |> equal(length(found), 1, output)
        continue if (empty(found))
        t |> equal(empty(found[0]), empty(want), "{line}: {found[0]}")
        for (part in split(want, "|")) {
            t |> has_issue(found[0], part) if (!empty(want))
        }
    }
    // no line of a grammar without a token shows the core's damage unless the builders are compared
    for (line in ["tokenless", "tokenless{by_core}"]) {
        let found = join([for (l in split(output, "\n")); l; where starts_with(l, "{line}: ")], "\n")
        t |> has_issue(found, "damaged.das:15:4")
        t |> has_issue(found, "[bison] the grammar names no token")
        t |> success(find(found, "builder_check:") < 0, found)
    }
}

[test(description = "expected_rr alone, matching the grammar's reduce/reduce count, leaves its shift/reduce conflicts a warning: the dangling else with expected_rr = 0 compiles clean and logs the shift/reduce line")]
def test_expected_rr_only_warns_shift_reduce(t : T?) {
    let warning = "[bison] ifs: 1 shift/reduce, 0 reduce/reduce conflicts, resolved by default:\nState 4 conflicts: 1 shift/reduce\n"
    var issues = ""
    let hits = logged_hits("warn_rr_only.das:20: {warning}") $ {
        issues = compile_issues("warn_rr_only.das", dangling_module("", ", expected_rr = 0"))
    }
    t |> equal(issues, "")
    t |> equal(hits, 1)
}

//! the enum `tok_module`'s grammar reads `NUM` from
let private TOK_ENUM = "enum Tok \{\n    NUM = 256\n\}\n"

//! a module whose `[bison]` body is `body` after the three lines of `head`, which declare `Tok`;
//! the annotation is line 13, the body's first line line 15
def private bison_module(head, body : string) : string =>
    replace(tok_module(head), "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n", body)

//! a module whose `[bison]` body is `body`, over `Tok.NUM`; the body's first line is line 15
def private grammar_module(body : string) : string => bison_module(TOK_ENUM, body)

[test(description = "two actions of one rule returning different types, or a pass-through of a value of another type, fail the compile at the rule's line")]
def test_type_agreement(t : T?) {
    let two_types = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    rule(\"e\", \"e NUM\") <| $(a : int; n : FlexToken) => \"two\"\n")
    let issues = compile_issues("types1.das", grammar_module(two_types))
    t |> has_issue(issues, "rule(\"e\", \"e NUM\"): the action returns another type than the one of rule(\"e\", \"NUM\")")
    t |> has_issue(issues, "types1.das:16:")
    let passed = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n    rule(\"e\", \"s\")\n"
        + "    rule(\"s\", \"NUM\") <| $(n : FlexToken) => \"s\"\n")
    let pass_issues = compile_issues("types2.das", grammar_module(passed))
    t |> has_issue(pass_issues, "rule(\"e\", \"s\"): the value passed on is not of the type of rule(\"e\", \"NUM\")")
    t |> has_issue(pass_issues, "types2.das:16:")
}

//! one compile-error case: the enum and the `[bison]` body, the message, and the line it is at
struct private MacroError {
    head : string
    body : string
    message : string
    line : int
}

//! a typed action of `NUM`, the rule every case that is not about the grammar's shape uses
let private NUM_RULE = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n"

[test(description = "every [bison] error has its message and its line: call shapes in the body, the four action checks, a root that yields nothing, the token enum's values, a kind past the map, an error of a precedence line, a bad right-hand side, an empty grammar, the annotation's own arguments")]
def test_macro_errors(t : T?) {
    let shape = "rule(\"lhs\", \"rhs\") or rule(\"lhs\", \"rhs\") <| $(values) \{ action \} expected"
    let body_only = "only rule, prec_left, prec_right, prec_nonassoc and root calls belong in a [bison] body"
    let cases <- [
        MacroError(head = TOK_ENUM, body = "    rule(\"e\")\n", message = shape, line = 15),
        MacroError(head = TOK_ENUM, body = "    rule(\"e\", \"NUM\", 1)\n", message = shape,
                   line = 15),
        MacroError(head = TOK_ENUM, body = "    let r = \"e\"\n    rule(r, \"NUM\")\n",
                   message = body_only, line = 15),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    rule(\"e\" + \"\", \"NUM\")\n",
                   message = shape, line = 16),
        MacroError(head = TOK_ENUM, body = "    prec_left(1)\n{NUM_RULE}",
                   message = "prec_left takes token names as strings", line = 15),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    print(\"e\")\n",
                   message = "{body_only}, not print", line = 16),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    rule(\"e\", \"NUM NUM\")\n",
                   message = "rule(\"e\", \"NUM NUM\") needs an action: 'e' yields a value and the right-hand side carries 2 values to pass on, not one", line = 16),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    rule(\"e\", \"e NUM\") <| $(a : int; n : FlexToken) \{\n    \}\n",
                   message = "rule(\"e\", \"e NUM\"): the action returns no value, the one of rule(\"e\", \"NUM\") does", line = 16),
        MacroError(head = TOK_ENUM,
                   body = "{NUM_RULE}    rule(\"e\", \"e NUM\") <| $(a : int) => a\n",
                   message = "rule(\"e\", \"e NUM\"): the action takes 1 arguments, the right-hand side carries 2 values", line = 16),
        MacroError(head = TOK_ENUM, body = "    rule(\"e\", \"NUM\") <| $(n) => 1\n",
                   message = "rule(\"e\", \"NUM\"): argument 'n' needs a type", line = 15),
        MacroError(head = TOK_ENUM,
                   body = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) \{\n    \}\n",
                   message = "[bison] the root rule 'e' yields no value", line = 13),
        MacroError(head = "enum Tok \{\n    NUM = 1 << 8\n\}\n", body = NUM_RULE,
                   message = "[bison] tokens = Tok: the value of NUM is not an integer literal",
                   line = 13),
        MacroError(head = "enum Tok : int64 \{\n    NUM = 5000000000l\n\}\n", body = NUM_RULE,
                   message = "[bison] tokens = Tok: NUM = 5000000000 does not fit a token kind, an int", line = 13),
        MacroError(head = "enum Tok \{\n    NUM = 70000\n\}\n", body = NUM_RULE,
                   message = "[bison] token kind 70000 is past 65535, the largest the kind map holds", line = 13),
        MacroError(head = "enum Tok \{\n    NUM = 256, PLUS = 43\n\}\n",
                   body = "    prec_left(\"+\", \"PLUS\")\n{NUM_RULE}",
                   message = "[bison] PLUS and '+' are the same token kind 43", line = 15),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    rule(\"e\", \"e + NUM\") <| $(a : int; n : FlexToken) => a\n",
                   message = "[bison] unexpected '+' at offset 2: a symbol is a name or a quoted character", line = 16),
        MacroError(head = TOK_ENUM, body = "    root(\"e\")\n",
                   message = "[bison] the grammar has no rules", line = 13),
        MacroError(head = TOK_ENUM, body = "{NUM_RULE}    root(\"f\")\n",
                   message = "[bison] root 'f' is not a rule", line = 13)
    ]
    for (i, c in count(), cases) {
        let issues = compile_issues("macro_error{i}.das", bison_module(c.head, c.body))
        t |> has_issue(issues, c.message)
        t |> has_issue(issues, "macro_error{i}.das:{c.line}:")
    }
    let two_args = replace(grammar_module(NUM_RULE), "def calc(var p : Parser)",
                           "def calc(var p : Parser; q : int)")
    t |> has_issue(compile_issues("two_args.das", two_args),
                   "[bison] takes one argument: var p : Parser")
    let no_lexer = replace(grammar_module(NUM_RULE), "lexer = lx)", "expected = 0)")
    t |> has_issue(compile_issues("no_lexer.das", no_lexer),
                   "[bison] needs tokens = <the token enum> and lexer = <the scan function>")
}

var private rf_reads = 0
var private rf_log : array<string>

//! calc_lex, counting its calls
def rf_lex(var lx : FlexLexer) : bool {
    rf_reads++
    return calc_lex(lx)
}

//! the reclassify hook of `rf_hooked`: logs its call, changes no kind
def rf_retag(p : Parser) : int {
    rf_log |> push("retag")
    return p.lexer.tok.kind
}

// Items an action refuses: a range refuses a low end past its high end at its high end, `@4`; `*`
// refuses 0 at the token's own position; `/` refuses 0 at the production's position; `^` with an
// empty `opt` refuses at the empty production's position; `<` refuses 0 naming `@7`, past its
// right-hand side; `<<` refuses 0 at a negative line; `+` writes `p.failed` by hand, which the
// accept reads
[bison(tokens = CTok, lexer = rf_lex)]
def rf_most(var p : Parser) : string {
    rule("list", "item") <| $(a : string) => a
    rule("list", "list item") <| $(a, b : string) => "{a} {b}"
    rule("item", "NUM") <| $(t : FlexToken) : string {
        rf_log |> push("num")
        return text(p.lexer, t)
    }
    rule("item", "'(' NUM '-' NUM ')'") <| $(a, b : FlexToken) : string {
        rf_log |> push("range")
        if (to_int(text(p.lexer, a)) > to_int(text(p.lexer, b))) {
            bison_refuse(p, "empty range", 4)
        }
        return "{text(p.lexer, a)}..{text(p.lexer, b)}"
    }
    rule("item", "'*' NUM") <| $(t : FlexToken) : string {
        rf_log |> push("star")
        p |> bison_refuse("no zero star", t.line, t.col) if (text(p.lexer, t) == "0")
        return "*{text(p.lexer, t)}"
    }
    rule("item", "'/' NUM") <| $(t : FlexToken) : string {
        rf_log |> push("slash")
        bison_refuse(p, "no zero slash") if (text(p.lexer, t) == "0")
        return "/{text(p.lexer, t)}"
    }
    rule("item", "'^' opt") <| $(o : string) => "^{o}"
    rule("opt", "") <| $() : string {
        rf_log |> push("opt")
        bison_refuse(p, "empty opt")
        return ""
    }
    rule("item", "'+' NUM") <| $(t : FlexToken) : string {
        p.failed = true
        return "+{text(p.lexer, t)}"
    }
    rule("item", "'<' NUM") <| $(t : FlexToken) : string {
        bison_refuse(p, "no zero lt", 7) if (text(p.lexer, t) == "0")
        return "<{text(p.lexer, t)}"
    }
    rule("item", "'<' '<' NUM") <| $(t : FlexToken) : string {
        bison_refuse(p, "no zero shift", -1, 2) if (text(p.lexer, t) == "0")
        return "<<{text(p.lexer, t)}"
    }
    root("list")
}

[bison(tokens = CTok, lexer = rf_lex, default_reduction = "accepting")]
def rf_accepting(var p : Parser) : string {
    rule("list", "item") <| $(a : string) => a
    rule("list", "list item") <| $(a, b : string) => "{a} {b}"
    rule("item", "NUM") <| $(t : FlexToken) : string {
        rf_log |> push("num")
        return text(p.lexer, t)
    }
    rule("item", "'(' NUM '-' NUM ')'") <| $(a, b : FlexToken) : string {
        rf_log |> push("range")
        if (to_int(text(p.lexer, a)) > to_int(text(p.lexer, b))) {
            bison_refuse(p, "empty range", 4)
        }
        return "{text(p.lexer, a)}..{text(p.lexer, b)}"
    }
    rule("item", "'^' opt") <| $(o : string) => "^{o}"
    rule("opt", "") <| $() : string {
        rf_log |> push("opt")
        bison_refuse(p, "empty opt")
        return ""
    }
    root("list")
}

[bison(tokens = CTok, lexer = rf_lex, default_reduction = "accepting", reclassify = rf_retag)]
def rf_hooked(var p : Parser) : string {
    rule("list", "item") <| $(a : string) => a
    rule("list", "list item") <| $(a, b : string) => "{a} {b}"
    rule("item", "NUM") <| $(t : FlexToken) : string {
        rf_log |> push("num")
        return text(p.lexer, t)
    }
    rule("item", "'(' NUM '-' NUM ')'") <| $(a, b : FlexToken) : string {
        rf_log |> push("range")
        if (to_int(text(p.lexer, a)) > to_int(text(p.lexer, b))) {
            bison_refuse(p, "empty range", 4)
        }
        return "{text(p.lexer, a)}..{text(p.lexer, b)}"
    }
    root("list")
}

//! runs `parse` over `src` read as `calc.txt`: its value or the error, the actions and hook calls
//! logged, and the lexer's calls
def rf_run(parse : function<(var p : Parser) : string>; src : string) : string {
    rf_reads = 0
    rf_log |> clear()
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let what = p.failed ? "{p.err} [{p.line}:{p.col}]" : v
    return "{what} | {join(rf_log, " ")} | {rf_reads}"
}

[test(description = "an action refuses the parse with bison_refuse: its text at the right-hand side's symbol it names (@4), at a token's own position, or at the production's first symbol; no further action runs and no further token is read")]
def test_action_refusal(t : T?) {
    t |> equal(rf_run(@@rf_most, "1 (2-5) 3"), "1 2..5 3 | num range num | 8")
    t |> equal(rf_run(@@rf_most, "1 (5-2) 3"), "calc.txt:1:6: empty range [1:6] | num range | 6")
    t |> equal(rf_run(@@rf_most, "1 *0 3"), "calc.txt:1:4: no zero star [1:4] | num star | 3")
    t |> equal(rf_run(@@rf_most, "1 /0 3"), "calc.txt:1:3: no zero slash [1:3] | num slash | 3")
    t |> equal(rf_run(@@rf_most, "1 /2 3"), "1 /2 3 | num slash num | 5")
}

[test(description = "a refusal in a default-reduced arm comes before the next token is read under most, with no token held, and after it under accepting; an empty production refuses at the lexer's position with no token held and at the held token's with one")]
def test_action_refusal_held(t : T?) {
    t |> equal(rf_run(@@rf_most, "(5-2) 7"), "calc.txt:1:4: empty range [1:4] | range | 5")
    t |> equal(rf_run(@@rf_accepting, "(5-2) 7"), "calc.txt:1:4: empty range [1:4] | range | 6")
    t |> equal(rf_run(@@rf_most, "1 ^  7"), "calc.txt:1:4: empty opt [1:4] | num opt | 2")
    t |> equal(rf_run(@@rf_accepting, "1 ^  7"), "calc.txt:1:6: empty opt [1:6] | num opt | 3")
}

[test(description = "only an action that calls bison_refuse is checked after it: an action that sets p.failed itself does not stop the parse, which fails at its accept at the end of input with no success value; a refusing action stops the parse before the reclassify hook, which runs after the same action when it does not refuse")]
def test_action_refusal_scope(t : T?) {
    rf_reads = 0
    rf_log |> clear()
    var p : Parser
    parser_open(p, "+1 2", "calc.txt")
    t |> equal(rf_most(p), "")
    t |> success(p.failed)
    t |> equal(p.err, "calc.txt:1:5: an action marked the parse failed")
    t |> equal(p.line, 1)
    t |> equal(rf_run(@@rf_hooked, "(2-5) 7"), "2..5 7 | range retag retag num | 7")
    t |> equal(rf_run(@@rf_hooked, "(5-2) 7"), "calc.txt:1:4: empty range [1:4] | range | 6")
}

var private oe_mode = ""
var private oe_calls = 0
var private oe_bound = false
var private oe_takes_end = false

//! the on_error hook of the `oe_*` grammars, by `oe_mode`: the end of input or `+` in place of the
//! refused token, the stacks it was handed, the expected set by name, a position of its own, the
//! read-time positions, the default message, a substitution of the end of input forever
[unused_argument(p)]
def oe_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    oe_calls++
    oe_bound = r.bound
    oe_takes_end = r.takes_end
    if (oe_mode == "end" || oe_mode == "loop") {
        return BisonAnswer(end_input = true)
    } elif (oe_mode == "plus") {
        return BisonAnswer(kind = '+')
    } elif (oe_mode == "stacks") {
        return BisonAnswer(text = "{r.name} read on {r.read_states} now {r.states}")
    } elif (oe_mode == "expected") {
        let want = join([for (x in invoke(expected)); r.names[x]], ", ")
        return BisonAnswer(text = "unexpected {r.name}, expected one of: {want}")
    } elif (oe_mode == "at") {
        return BisonAnswer(text = "{r.name} at {r.line}:{r.col}", line = 9, col = 8)
    } elif (oe_mode == "positions") {
        return BisonAnswer(text = "{r.name} positions {r.read_positions} top {bison_position_at(r, 0)}")
    }
    return BisonAnswer()
}

// one expression and nothing after it, as the hook allows: `( 0 )` is refused by its action
[bison(tokens = CTok, lexer = rf_lex, on_error = oe_hook)]
def oe_most(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("term", "'(' NUM ')'") <| $(n : FlexToken) : string {
        bison_refuse(p, "zero in parentheses") if (text(p.lexer, n) == "0")
        return text(p.lexer, n)
    }
    root("expr")
}

// `oe_most` whose hook reads no position: `positions = false`
[bison(tokens = CTok, lexer = rf_lex, on_error = oe_hook, positions = false)]
def oe_quiet(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("term", "'(' NUM ')'") <| $(n : FlexToken) : string {
        bison_refuse(p, "zero in parentheses") if (text(p.lexer, n) == "0")
        return text(p.lexer, n)
    }
    root("expr")
}

[test(description = "positions = false: a hook that reads no position gets none, and one that reads them anyway gets an empty read_positions and -1,-1 from bison_position_at - the driver keeps the position stack its refusing action reads but no read-time positions, and the action's refusal, the values, the hook's other facts and the substitutions are those of the grammar without the argument")]
def test_positions_only_where_read(t : T?) {
    for (mode in ["", "end", "plus", "stacks", "expected", "at"]) {
        for (src in ["1 + 2", "1 + ) 3", "1 2", "1 ) 2", "(0) 1", "1 + (0)", "(3) * 2 + (0"]) {
            t |> equal(oe_run(@@oe_quiet, mode, src), oe_run(@@oe_most, mode, src), "{mode} '{src}'")
        }
    }
    t |> equal(oe_run(@@oe_most, "positions", "(1 2"), "calc.txt:1:4: NUM positions [ 0,0, 1,1, 1,2] top 1,2 | 1 | 3 | 2")
    t |> equal(oe_run(@@oe_quiet, "positions", "(1 2"), "calc.txt:1:4: NUM positions [] top -1,-1 | 1 | 3 | 2")
    t |> success(typeinfo has_field<bison`at>(make_oe_quiet_stacks(0)), "the refusing action's positions")
    t |> success(!(typeinfo has_field<bison`saved_at>(make_oe_quiet_stacks(0))), "no read-time positions")
    t |> success(typeinfo has_field<bison`saved_at>(make_oe_most_stacks(0)), "the hook's read-time positions")
    t |> success(!(typeinfo has_field<bison`saved_at>(make_rf_most_stacks(0))), "no hook, no read-time positions")
}

[bison(tokens = CTok, lexer = rf_lex, on_error = oe_hook, default_reduction = "consistent")]
def oe_consistent(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

[bison(tokens = CTok, lexer = rf_lex, on_error = oe_hook, default_reduction = "accepting")]
def oe_accepting(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

// A ::= B ::= A, the cycle of `reduce_loop`, with the hook
[bison(tokens = LoopTok, lexer = loop_lex, on_error = oe_hook)]
def oe_loop(var p : Parser) : int {
    rule("A", "B") <| $(b : int) => b
    rule("S", "B") <| $(b : int) => b
    rule("B", "A")
    rule("B", "X") <| $(x : FlexToken) => 1
    root("S")
}

//! runs `parse` with the hook in `mode` over `src`: its value or error, the hook's calls, the
//! lexer's calls and the text of the token the lexer holds
def oe_run(parse : function<(var p : Parser) : string>; mode, src : string) : string {
    oe_mode = mode
    oe_calls = 0
    rf_reads = 0
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let what = p.failed ? p.err : v
    return "{what} | {oe_calls} | {rf_reads} | {text(p.lexer, p.lexer.tok)}"
}

[test(description = "on_error: the hook takes the end of input in place of a stray token after one root - the parse succeeds with the root's tree and the token stays the lexer's, unread past - under most, consistent and accepting, after default reduces or before them; an end of input the state refuses gives the default message")]
def test_on_error_end(t : T?) {
    for (parse in [@@oe_most, @@oe_consistent, @@oe_accepting]) {
        t |> equal(oe_run(parse, "end", "1 + 2 ) 3"), "(1+2) | 1 | 4 | )")
        t |> equal(oe_run(parse, "end", "1 * 2 ) 3"), "(1*2) | 1 | 4 | )")
        t |> equal(oe_run(parse, "end", "1 + ) 3"), "{oe_run(parse, "", "1 + ) 3")}")
    }
    t |> equal(oe_run(@@oe_most, "", "1 + ) 3"), "calc.txt:1:5: unexpected ')', expected one of: NUM, '(' | 1 | 3 | )")
}

[test(description = "on_error: the hook's text and position replace the default message's; the expected set it asks for is the default message's; it is handed the stack the token was read on and the stack now - apart under most, which reduced on the token first; a kind it gives is the token's, shifted as that kind")]
def test_on_error_answer(t : T?) {
    t |> equal(oe_run(@@oe_most, "at", "1 2"), "calc.txt:9:8: NUM at 1:3 | 1 | 2 | 2")
    t |> equal(oe_run(@@oe_most, "expected", "1 + )"), oe_run(@@oe_most, "", "1 + )"))
    t |> equal(oe_run(@@oe_most, "expected", "1 2"), oe_run(@@oe_most, "", "1 2"))
    t |> equal(oe_run(@@oe_most, "stacks", "1 )"), "calc.txt:1:3: ')' read on [ 0, 2] now [ 0, 1] | 1 | 2 | )")
    t |> equal(oe_run(@@oe_accepting, "stacks", "1 )"), "calc.txt:1:3: token kind 41 read on [ 0, 3] now [ 0, 3] | 1 | 2 | )")
    t |> equal(oe_run(@@oe_most, "plus", "1 ) 2"), "(1+2) | 1 | 4 | 2")
}

[test(description = "on_error: a substitution the reduce bound refuses is not taken - the hook that answers the end of input on every refusal is called once and the parse fails at the bound; the hook is not called for an action's refusal nor for a lexer error, whose texts pass through")]
def test_on_error_bound(t : T?) {
    oe_mode = "loop"
    oe_calls = 0
    var p : Parser
    parser_open(p, "x")
    t |> equal(oe_loop(p), 0)
    t |> equal(p.err, "1:2: unexpected end of input, expected one of: ")
    t |> equal(oe_calls, 1)
    t |> equal(oe_run(@@oe_most, "end", "(0) 1"), "calc.txt:1:1: zero in parentheses | 0 | 3 | )")
    t |> equal(oe_run(@@oe_most, "end", "1 + $"), "{oe_run(@@oe_most, "", "1 + $")}")
    let lexed = oe_run(@@oe_most, "end", "1 + $")
    t |> equal(oe_calls, 0)
    t |> success(starts_with(lexed, "calc.txt:1:5: "), lexed)
}

//! the on_error hook of `si_paren`: the construct the refused token ended, the left-hand side of the
//! read-time top state's first kernel item, from the emitted `si_items`
[unused_argument(p, expected)]
def si_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    oe_calls++
    let top = r.read_states[length(r.read_states) - 1]
    let item = si_items[top][0]
    let lhs = slice(item, 0, find(item, " ::="))
    return BisonAnswer(text = "while parsing {lhs}: {join(si_items[top], "; ")}")
}

[bison(tokens = CTok, lexer = rf_lex, on_error = si_hook, state_items = "si_items")]
def si_paren(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("term", "'(' expr ')'") <| $(e : string) => e
    root("expr")
}

[test(description = "state_items = name emits every state's kernel items in words; an on_error hook names the construct of two different refusing states from the read-time top state's items")]
def test_state_items_hook(t : T?) {
    t |> equal(oe_run(@@si_paren, "", "1 + )"), "calc.txt:1:5: while parsing expr: expr ::= expr '+' . term | 1 | 3 | )")
    t |> equal(oe_run(@@si_paren, "", "( 1 2"), "calc.txt:1:5: while parsing term: term ::= '(' expr . ')'; expr ::= expr . '+' term | 1 | 3 | 2")
    t |> equal(si_items[0], ["<start> ::= . expr"])
}

[flex]
def ps_scan(var lx : FlexLexer) : bool {
    rule("[0-9]+") {
        lx |> emit(CTok.NUM)
    }
    rule("[\\-+*();\{\}]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ \\t\\r\\n]+") {
    }
}

//! ps_scan, recording before each scan where the token it returned before ended: `prev_end` the
//! input offset past its last byte, `prev_end_line` its line
def ps_lex(var lx : FlexLexer) : bool {
    lx.prev_end = lx.tok.start + lx.tok.len
    lx.prev_end_line = lx.tok.line
    return ps_scan(lx)
}

//! the column just past the token before the current one, from the offset `ps_lex` recorded
def ps_end_col(lx : FlexLexer) : int {
    var start = lx.prev_end
    while (start > 0 && int(lx.bytes[start - 1]) != '\n') {
        start--
    }
    return lx.prev_end - start + 1
}

//! whether state `s` was entered on symbol `sym`: its kernel items have the dot right after it
def ps_entered_on(s : int; sym : string) : bool {
    let i = find_index_if(ps_items[s]) $(it) => find(it, "{sym} .") >= 0
    return i >= 0
}

//! the depth of the read-time stack's unclosed `opener`: walking down from the top, the first state
//! entered on it that no state entered on `closer` above it closes - the read-time stack still holds
//! the constructs the refused token's reduces closed; -1 if none
def ps_opener_depth(r : BisonRefusal; opener, closer : string) : int {
    let n = length(r.read_states)
    var closed = 0
    for (d in range(n)) {
        let s = r.read_states[n - 1 - d]
        if (ps_entered_on(s, closer)) {
            closed++
        } elif (ps_entered_on(s, opener)) {
            return d if (closed == 0)
            closed--
        }
    }
    return -1
}

//! the on_error hook of the `ps_*` grammars, clang's way: a missing closer names its opener's
//! position, a missing `;` is reported just past the token before the refused one
def ps_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let want <- [for (x in invoke(expected)); r.names[x]]
    for (pair in [("')'", "'('"), ("'\}'", "'\{'")]) {
        continue if (find_index(want, pair._0) < 0)
        let at = bison_position_at(r, ps_opener_depth(r, pair._1, pair._0))
        return BisonAnswer(text = "expected {pair._0} to match {pair._1} at {at.x}:{at.y}")
    }
    if (find_index(want, "';'") >= 0) {
        return BisonAnswer(text = "expected ';' after expression", line = p.lexer.prev_end_line,
                           col = ps_end_col(p.lexer))
    }
    return BisonAnswer()
}

[bison(tokens = CTok, lexer = ps_lex, on_error = ps_hook, state_items = "ps_items", positions = true)]
def ps_most(var p : Parser) : string {
    rule("prog", "stmts") <| $(a : string) => a
    rule("stmts", "stmt") <| $(a : string) => a
    rule("stmts", "stmts stmt") <| $(a, b : string) => "{a} {b}"
    rule("stmt", "expr ';'") <| $(e : string) => "{e};"
    rule("stmt", "'\{' stmts '\}'") <| $(a : string) => "\{{a}\}"
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' factor") <| $(a, b : string) => "({a}*{b})"
    rule("term", "factor") <| $(a : string) => a
    rule("factor", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("factor", "'(' expr ')'") <| $(e : string) => e
    root("prog")
}

[bison(tokens = CTok, lexer = ps_lex, on_error = ps_hook, positions = true, default_reduction = "consistent")]
def ps_consistent(var p : Parser) : string {
    rule("prog", "stmts") <| $(a : string) => a
    rule("stmts", "stmt") <| $(a : string) => a
    rule("stmts", "stmts stmt") <| $(a, b : string) => "{a} {b}"
    rule("stmt", "expr ';'") <| $(e : string) => "{e};"
    rule("stmt", "'\{' stmts '\}'") <| $(a : string) => "\{{a}\}"
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' factor") <| $(a, b : string) => "({a}*{b})"
    rule("term", "factor") <| $(a : string) => a
    rule("factor", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("factor", "'(' expr ')'") <| $(e : string) => e
    root("prog")
}

[bison(tokens = CTok, lexer = ps_lex, on_error = ps_hook, positions = true, default_reduction = "accepting")]
def ps_accepting(var p : Parser) : string {
    rule("prog", "stmts") <| $(a : string) => a
    rule("stmts", "stmt") <| $(a : string) => a
    rule("stmts", "stmts stmt") <| $(a, b : string) => "{a} {b}"
    rule("stmt", "expr ';'") <| $(e : string) => "{e};"
    rule("stmt", "'\{' stmts '\}'") <| $(a : string) => "\{{a}\}"
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' factor") <| $(a, b : string) => "({a}*{b})"
    rule("term", "factor") <| $(a : string) => a
    rule("factor", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("factor", "'(' expr ')'") <| $(e : string) => e
    root("prog")
}

// the same grammar and hook without positions = true: no position stack
[bison(tokens = CTok, lexer = ps_lex, on_error = ps_hook)]
def ps_plain(var p : Parser) : string {
    rule("prog", "stmts") <| $(a : string) => a
    rule("stmts", "stmt") <| $(a : string) => a
    rule("stmts", "stmts stmt") <| $(a, b : string) => "{a} {b}"
    rule("stmt", "expr ';'") <| $(e : string) => "{e};"
    rule("stmt", "'\{' stmts '\}'") <| $(a : string) => "\{{a}\}"
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' factor") <| $(a, b : string) => "({a}*{b})"
    rule("term", "factor") <| $(a : string) => a
    rule("factor", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("factor", "'(' expr ')'") <| $(e : string) => e
    root("prog")
}

//! runs `parse` over `src` read as `s.c`: its value or its error
def ps_run(parse : function<(var p : Parser) : string>; src : string) : string {
    var p : Parser
    parser_open(p, src, "s.c")
    let v = invoke(parse, p)
    return p.failed ? p.err : v
}

[test(description = "stack positions: an unclosed parenthesis is reported at the refused token with the position of the right opener from the read-time stack - the same under most, which reduced on the token first, consistent and accepting; an unclosed block's opener many reduces back; a hook of a grammar that keeps no position stack gets none")]
def test_stack_positions(t : T?) {
    let nested = "1 + ( 2 * ( 3 + 4 ) + 5 ;"
    let unclosed = "\{ 1 ;\n  \{ 2 ; \}\n  3 * ( 4 ) ;"
    for (parse in [@@ps_most, @@ps_consistent, @@ps_accepting]) {
        t |> equal(ps_run(parse, nested), "s.c:1:25: expected ')' to match '(' at 1:5")
        t |> equal(ps_run(parse, unclosed), "s.c:3:14: expected '\}' to match '\{' at 1:1")
        t |> equal(ps_run(parse, "\{ 1 ; \} ( 2 * ( 3 ) ;"), "s.c:1:21: expected ')' to match '(' at 1:9")
        t |> equal(ps_run(parse, "\{ 1 ; \} \{ 2 ; ( 3 ) ; \{ 4 ; \}"), "s.c:1:30: expected '\}' to match '\{' at 1:9")
        t |> equal(ps_run(parse, "1 ; \{ ( 2 ) ; \} 3 * 4 ;"), "1; \{2;\} (3*4);")
    }
    t |> equal(ps_run(@@ps_plain, nested), "s.c:1:25: expected ')' to match '(' at -1:-1")
}

[test(description = "stack positions: bison_position_at counts depth from the read-time stack's top, 0 the symbol just below the refused token; the start state's entry, a negative depth, a depth past the stack and a refusal without positions answer int2(-1, -1)")]
def test_position_at(t : T?) {
    let r = BisonRefusal(read_states <- [0, 3, 7], read_positions <- [int2(0, 0), int2(1, 1), int2(2, 5)])
    t |> equal(bison_position_at(r, 0), int2(2, 5))
    t |> equal(bison_position_at(r, 1), int2(1, 1))
    t |> equal(bison_position_at(r, 2), int2(-1, -1))
    t |> equal(bison_position_at(r, -1), int2(-1, -1))
    t |> equal(bison_position_at(r, 9), int2(-1, -1))
    t |> equal(bison_position_at(BisonRefusal(read_states <- [0, 3]), 0), int2(-1, -1))
}

[test(description = "the previous token's end is the lexer's: a lexer that records where the token before the current one ended lets the hook report a missing ';' just past the expression, on the line before the refused token too")]
def test_previous_token_end(t : T?) {
    for (parse in [@@ps_most, @@ps_accepting, @@ps_plain]) {
        t |> equal(ps_run(parse, "1 + 2 3 ;"), "s.c:1:6: expected ';' after expression")
        t |> equal(ps_run(parse, "1 ;\n  (4 * 5)\n3 ;"), "s.c:2:10: expected ';' after expression")
    }
}

//! a token of the array lexer: the fields the driver reads and the number's value
struct AlToken {
    kind : int
    line : int
    col : int
    value : int
}

//! a lexer over a pre-made token array: a scan copies the next entry and allocates nothing
struct AlLexer {
    kinds : array<int>
    values : array<int>
    pos : int
    line : int
    col : int
    tok : AlToken
    failed : bool
    err : string
    file : string
}

struct AlParser : ParserStatus {
    lexer : AlLexer
    nested : string                 //!< the input the `@` action parses with the same function
}

enum AlTok {
    NUM = 256
}

def al_scan(var lx : AlLexer) : bool {
    return false if (lx.pos >= length(lx.kinds))
    if (lx.kinds[lx.pos] == '!') {
        lx.failed = true
        lx.err = "bad byte"
        return false
    }
    lx.tok = AlToken(kind = lx.kinds[lx.pos], line = 1, col = lx.pos + 1, value = lx.values[lx.pos])
    lx.pos++
    return true
}

//! the parser of `src`: a digit is a NUM of its value, `!` a lexer error, every other byte but a
//! blank its own kind
def al_open(var p : AlParser; src : string) {
    p.lexer.kinds |> clear()
    p.lexer.values |> clear()
    for (c in src) {
        continue if (c == ' ')
        p.lexer.kinds |> push(is_number(c) ? int(AlTok.NUM) : c)
        p.lexer.values |> push(is_number(c) ? c - '0' : 0)
    }
    p.lexer.pos = 0
    p.lexer.failed = false
    p.failed = false
}

var private al_own_context = false
var private al_inner : AlParser
var private al_inner_stacks <- make_al_calc_stacks(0)

//! `src` parsed by `al_calc` on a kept parser whose tokens are made once per input, -1 when it
//! fails: over the global context, or with `al_own_context` over a context of its own
def al_nested(src : string) : int {
    if (al_inner.nested != src) {
        al_open(al_inner, src)
        al_inner.nested = src
    }
    al_inner.lexer.pos = 0
    al_inner.lexer.failed = false
    al_inner.failed = false
    let v = al_own_context ? al_calc_with(al_inner, al_inner_stacks) : al_calc(al_inner)
    return al_inner.failed ? -1 : v
}

[bison(tokens = AlTok, lexer = al_scan)]
def al_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
    rule("f", "'@'") <| $() => al_nested(p.nested)
}

[bison(tokens = AlTok, lexer = al_scan, stack_reserve = 600, counted = "al_reserved_counted")]
def al_reserved(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
}

[bison(tokens = AlTok, lexer = al_scan, counters = true)]
def al_counted(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
}

//! `al_calc` whose `@` panics when the parser's `nested` says so, else is 7
[bison(tokens = AlTok, lexer = al_scan)]
def pk_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
    rule("f", "'@'") <| $() : int {
        panic("an action panics") if (p.nested == "panic")
        return 7
    }
}

//! the heap blocks one parse of `p` by `parse` allocates, and its value
def al_count(var p : AlParser; parse : function<(var p : AlParser) : int>) : tuple<blocks : uint64; value : int> {
    p.lexer.pos = 0
    let before = heap_allocation_count()
    let v = invoke(parse, p)
    return (blocks = heap_allocation_count() - before, value = v)
}

[test(description = "the driver's stacks are kept between parses: after a first parse of a 2,001-token sum, three more allocate no heap block; a deeper input grows the stacks once and then parses with none; a failed parse leaves nothing the next one sees; stack_reserve reserves the stacks when the context starts, so the first parse no deeper allocates nothing either")]
def test_no_allocation_after_warmup(t : T?) {
    var flat : AlParser
    al_open(flat, repeat("1 + 2 * 3 + ", 333) + "(4)")
    t |> equal(length(flat.lexer.kinds), 2001)
    t |> equal(al_count(flat, @@al_calc).value, 2335)
    for (_ in range(3)) {
        let r = al_count(flat, @@al_calc)
        t |> equal(r.value, 2335)
        t |> equal(r.blocks, 0ul)
    }
    var deep : AlParser
    al_open(deep, repeat("(", 300) + "7" + repeat(")", 300))
    let grow = al_count(deep, @@al_calc)
    t |> equal(grow.value, 7)
    t |> success(grow.blocks > 0ul, "a deeper input grows the kept stacks")
    t |> equal(al_count(deep, @@al_calc).blocks, 0ul)
    t |> equal(al_count(flat, @@al_calc).blocks, 0ul)
    var bad : AlParser
    al_open(bad, repeat("(", 200) + "1 + + 2")
    al_count(bad, @@al_calc)
    t |> success(bad.failed, "the parse fails at the second +")
    let after = al_count(flat, @@al_calc)
    t |> equal(after.value, 2335)
    t |> success(!flat.failed, flat.err)
    t |> equal(after.blocks, 0ul)
    var reserved : AlParser
    al_open(reserved, repeat("(", 290) + "7" + repeat(")", 290))
    let first = al_count(reserved, @@al_reserved)
    t |> equal(first.value, 7)
    let again = al_count(reserved, @@al_reserved)
    t |> equal(again.blocks, 0ul)
    t |> equal(first.blocks, 0ul)
}

[test(description = "a parse started inside an action of a running parse of the same function grows stacks of its own: the outer parse's value is right, and the kept stacks are the outer ones, so the next parse no deeper than the outer allocates nothing; a nested parse that fails leaves the outer parse unharmed")]
def test_reentrant_parse(t : T?) {
    var p : AlParser
    al_open(p, "2 * @ + 3")
    p.nested = "(4 + 5) * 6"
    t |> equal(al_count(p, @@al_calc).value, 111)
    t |> success(!p.failed, p.err)
    var flat : AlParser
    al_open(flat, repeat("1 + ", 50) + "1")
    t |> equal(al_count(flat, @@al_calc).value, 51)
    al_open(p, "2 * @ + (3 * @)")
    p.nested = "1 + + 2"
    t |> equal(al_count(p, @@al_calc).value, -5)
    t |> success(!p.failed, "a nested parse's failure is its own parser's")
    p.nested = "8"
    al_open(p, repeat("(", 60) + "@ + 1" + repeat(")", 60))
    t |> equal(al_count(p, @@al_calc).value, 9)
    var deep : AlParser
    al_open(deep, repeat("(", 60) + "8 + 1" + repeat(")", 60))
    t |> equal(al_count(deep, @@al_calc).blocks, 0ul)
}

[test(description = "a panic out of an action leaves the context marked in use: a later parse over it still gives the right value, on a fresh context of its own; after the caller's recover calls <func>_release(), the next parse runs on the kept stacks the panicked parse grew and allocates nothing")]
def test_panic_in_action(t : T?) {
    let src = repeat("(", 40) + "1 + @" + repeat(")", 40)
    var p : AlParser
    al_open(p, src)
    p.nested = "panic"
    var panicked = false
    try {
        pk_calc(p)
    } recover {
        panicked = true
    }
    t |> success(panicked, "the action panicked")
    var q : AlParser
    al_open(q, src)
    let marked = al_count(q, @@pk_calc)
    t |> equal(marked.value, 8)
    t |> success(marked.blocks > 0ul, "a context left marked in use is not reused")
    pk_calc_release()
    let released = al_count(q, @@pk_calc)
    t |> equal(released.value, 8)
    t |> equal(released.blocks, 0ul)
    t |> equal(al_count(q, @@pk_calc).blocks, 0ul)
}

[test(description = "bison_refuse past the right-hand side (@7 of two symbols) refuses at the production's position; a negative line refuses at the production's position too, never leaking the -1 marker")]
def test_action_refusal_clamp(t : T?) {
    t |> equal(rf_run(@@rf_most, "1 <0 3"), "calc.txt:1:3: no zero lt [1:3] | num | 3")
    t |> equal(rf_run(@@rf_most, "1 <<0 3"), "calc.txt:1:3: no zero shift [1:3] | num | 4")
    t |> equal(rf_run(@@rf_most, "1 <5 <<6"), "1 <5 <<6 | num | 7")
}

//! whether token `t` is the 0 a helper of `hp_list` finds: the helper returns it, the action refuses
def hp_zero(p : Parser; t : FlexToken) : bool => text(p.lexer, t) == "0"

[bison(tokens = CTok, lexer = calc_lex)]
def hp_list(var p : Parser) : string {
    rule("list", "item") <| $(a : string) => a
    rule("list", "list item") <| $(a, b : string) => "{a} {b}"
    rule("item", "NUM") <| $(t : FlexToken) : string {
        bison_refuse(p, "helper says no") if (hp_zero(p, t))
        return text(p.lexer, t)
    }
    rule("item", "'(' NUM ')'") <| $(t : FlexToken) : string {
        bison_refuse(p, "paren says no") if (hp_zero(p, t))
        return "({text(p.lexer, t)})"
    }
}

[test(description = "a helper that finds the refusal returns it and the action calls bison_refuse: the first refusing item is reported at its own position, never a later arm; bison_refuse called in a helper fails the compile")]
def test_refuse_in_helper(t : T?) {
    for (src in ["0 1", "0", "0 1 (5)"]) {
        var p : Parser
        parser_open(p, src, "x.txt")
        t |> equal(hp_list(p), "")
        t |> equal(p.err, "x.txt:1:1: helper says no")
        t |> equal(p.line, 1)
    }
    var q : Parser
    parser_open(q, "1 (0)", "x.txt")
    hp_list(q)
    t |> equal(q.err, "x.txt:1:3: paren says no")
    let body = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) : int \{\n        nope(p)\n        return 1\n    \}\n"
    let helper = replace(grammar_module(body), "[bison(",
                         "def nope(var p : Parser) \{\n    bison_refuse(p, \"helper says no\")\n\}\n[bison(")
    t |> has_issue(compile_issues("refuse_helper.das", helper),
                   "bison_refuse is called only directly in a [bison] rule's action")
    let direct = replace(grammar_module(body), "        nope(p)\n", "        bison_refuse(p, \"no\") if (n.line < 0)\n")
    t |> equal(compile_issues("refuse_direct.das", direct), "")
}

var private ra_after = 0

// actions with statements after their refusal, each counting in `ra_after`: `^` refuses as its first
// statement, `*` inside a nested `if`, `/` inside a loop on its second turn; `<` declares no result
// type; `-` is a rule without a value, its action void, refusing whenever a token is read; `+` refuses
// through a call with named arguments
[bison(tokens = CTok, lexer = calc_lex, counted = "ra_counted")]
def ra_calc(var p : Parser) : int {
    rule("list", "item") <| $(a : int) => a
    rule("list", "list item") <| $(a, b : int) => a + b
    rule("item", "NUM") <| $(t : FlexToken) => to_int(text(p.lexer, t))
    rule("item", "'^'") <| $() : int {
        bison_refuse(p, "caret")
        ra_after++
        return 7
    }
    rule("item", "'*' NUM") <| $(t : FlexToken) : int {
        let n = to_int(text(p.lexer, t))
        if (n > 0) {
            if (n == 5) {
                bison_refuse(p, "five", t.line, t.col)
                ra_after++
            }
            ra_after += 10
        }
        ra_after += 100
        return n
    }
    rule("item", "'/' NUM") <| $(t : FlexToken) : int {
        for (i in range(3)) {
            ra_after++
            bison_refuse(p, "turn") if (i == 1 && text(p.lexer, t) == "0")
        }
        ra_after += 10
        return 2
    }
    rule("item", "'<' NUM") <| $(t : FlexToken) {
        bison_refuse(p, "lt") if (text(p.lexer, t) == "0")
        ra_after++
        return 3
    }
    rule("item", "mark NUM") <| $(t : FlexToken) => 4
    rule("item", "'+' NUM") <| $(t : FlexToken) : int {
        if (text(p.lexer, t) == "0") {
            bison_refuse([p = p, text = "named", line = t.line, col = t.col])
            ra_after++
        }
        ra_after += 10
        return 5
    }
    rule("mark", "'-'") <| $() {
        bison_refuse(p, "minus") if (p.lexer.tok.line > 0)
        ra_after++
    }
    root("list")
}

//! `ra_calc` over `src` read as `calc.txt`: its value or the error, then `ra_after`
def private ra_run(src : string) : string {
    ra_after = 0
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = ra_calc(p)
    return p.failed ? "{p.err} | {ra_after}" : "{v} | {ra_after}"
}

[test(description = "bison_refuse leaves its action at once, as bison's YYERROR: no statement after it runs - as the first statement, in a nested if, in a loop, in an action without a declared result type, in a void action of a rule without a value, called with named arguments - and the parse stops with the refusal's text")]
def test_refusal_leaves_action(t : T?) {
    t |> equal(ra_run("1 *3 /4 <2"), "9 | 124")
    t |> equal(ra_run("1 ^ 2"), "calc.txt:1:3: caret | 0")
    t |> equal(ra_run("1 *5 2"), "calc.txt:1:4: five | 0")
    t |> equal(ra_run("/0"), "calc.txt:1:1: turn | 2")
    t |> equal(ra_run("<0 1"), "calc.txt:1:1: lt | 0")
    t |> equal(ra_run("1 - 4"), "calc.txt:1:3: minus | 0")
    t |> equal(ra_run("+1 +0"), "calc.txt:1:5: named | 10")
}

//! `ra_counted` over `src` on a fresh context: whether it failed, its action calls and value writes
def private ra_counts(src : string) : tuple<failed : bool; calls : int64; writes : int64> {
    var ctx <- make_ra_counted_stacks(0)
    var p : Parser
    parser_open(p, src, "")
    ra_counted_with(p, ctx)
    return (failed = p.failed, calls = ctx.counts[int(BisonCount.action_calls)],
            writes = ctx.counts[int(BisonCount.value_writes)])
}

[test(description = "the counted twin counts a refusing action's call and no write of its value: the refused action adds one action call and no value write to the counts of the parse before it")]
def test_counted_refusal(t : T?) {
    let alone = ra_counts("^")
    t |> success(alone.failed)
    t |> equal(alone.calls, 1l)
    t |> equal(alone.writes, 0l)
    let good = ra_counts("1")
    let refused = ra_counts("1 ^")
    t |> success(!good.failed && refused.failed)
    t |> equal(refused.calls - good.calls, 1l)
    t |> equal(refused.writes - good.writes, 0l)
}

[test(description = "a refusing action's result is not written: on a fresh context every slot of the value stack its rule's value would be written to holds the default, not the action's 7")]
def test_refusal_writes_no_value(t : T?) {
    var ctx <- make_ra_calc_stacks(0)
    var p : Parser
    parser_open(p, "^", "")
    ra_calc_with(p, ctx)
    t |> success(p.failed)
    t |> success(!empty(ctx.bison`v`0), "the int stack grows with the room")
    for (v in ctx.bison`v`0) {
        t |> equal(v, 0)
    }
    parser_open(p, "4", "")
    t |> equal(ra_calc_with(p, ctx), 4)
    t |> success(length(ctx.bison`v`0) > 1, "the same stack takes a value written")
}

//! the compile issues of a grammar whose action is `action`, under `require daslib/match` and beside
//! `each_one`, which invokes the block it is given; the action's first statement is line 20
def private refuse_issues(name, action : string) : string {
    let body = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) : int \{\n{action}        return 1\n    \}\n"
    let src = replace(replace(grammar_module(body), "[bison(", "def each_one(blk : block<() : void>) \{\n    invoke(blk)\n\}\n[bison("),
                      "require bison/bison_macro\n", "require bison/bison_macro\nrequire daslib/match\n")
    return compile_issues(name, src)
}

[test(description = "bison_refuse in a block, lambda, generator or match arm inside an action fails the compile at the call, a return there would leave the block, not the action; so does a bison_refuse that is not a statement of its own - an argument, a returned value, a branch of ?:, a call in a finally block of the action or of a block in it; a named-argument call is a refusal too")]
def test_refuse_in_block(t : T?) {
    let nested = "bison_refuse must be called in the rule's action itself, not in a block, lambda, generator or match arm inside it: it leaves the action at once"
    let loose = "bison_refuse must be a statement of its own in the rule's action, outside a finally block: it leaves the action at once"
    let forms <- [
        ("refuse_block.das", "        each_one() $() \{\n            bison_refuse(p, \"no\")\n        \}\n", nested, 21),
        ("refuse_lambda.das", "        var l = @() \{\n            bison_refuse(p, \"no\")\n        \}\n        l()\n", nested, 21),
        ("refuse_gen.das", "        var g <- generator<int>() <| $() \{\n            bison_refuse(p, \"no\")\n            return false\n        \}\n", nested, 21),
        ("refuse_match.das", "        match (n.line) \{\n            0 => \{\n                bison_refuse(p, \"no\")\n            \}\n            _ => \{\n            \}\n        \}\n", nested, 22),
        ("refuse_arg.das", "        debug(bison_refuse(p, \"no\"))\n", loose, 20),
        ("refuse_named_arg.das", "        debug(bison_refuse([p = p, text = \"no\"]))\n", loose, 20),
        ("refuse_ret.das", "        if (n.line < 0) \{\n            return bison_refuse(p, \"no\")\n        \}\n", loose, 21),
        ("refuse_ternary.das", "        n.line < 0 ? bison_refuse(p, \"a\") : bison_refuse(p, \"b\")\n", loose, 20),
        ("refuse_finally.das", "        \{\n            debug(n.line)\n        \} finally \{\n            bison_refuse(p, \"no\")\n        \}\n", loose, 23)
    ]
    for (f in forms) {
        let issues = refuse_issues(f._0, f._1)
        t |> has_issue(issues, f._2)
        t |> has_issue(issues, "{f._0}:{f._3}:")
    }
    let own = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) : int \{\n        return 1\n    \} finally \{\n        bison_refuse(p, \"no\")\n    \}\n"
    let own_issues = compile_issues("refuse_own_finally.das", grammar_module(own))
    t |> has_issue(own_issues, loose)
    t |> has_issue(own_issues, "refuse_own_finally.das:18:")
}

//! a void action whose `stmts` follow the line `t` is read in, in a module that requires
//! `daslib/lint`: its compile issues; the action's first statement is line 18
def private lint_refuse_issues(name, stmts : string) : string {
    let body = "    rule(\"e\", \"NUM m\") <| $(n : FlexToken) => 1\n    rule(\"m\", \"NUM\") <| $(t : FlexToken) \{\n{stmts}    \}\n"
    let src = replace(grammar_module(body), "require bison/bison_macro\n", "require bison/bison_macro\nrequire daslib/lint\n")
    return compile_issues(name, src)
}

[test(description = "a statement after an unconditional bison_refuse in a void action never runs, and the lint reports it as LINT001 unreachable code at that statement; a refusal as the last statement, in both arms of an if, in one arm with code after the if, or in a loop leaves no finding")]
def test_refusal_unreachable_lint(t : T?) {
    let dead = lint_refuse_issues("refuse_dead.das", "        bison_refuse(p, \"no\")\n        debug(t.line)\n")
    t |> has_issue(dead, "LINT001: unreachable code")
    t |> has_issue(dead, "refuse_dead.das:19:")
    t |> equal(count(dead, "LINT0"), 1, dead)
    let clean <- [
        "        debug(t.line)\n        bison_refuse(p, \"no\")\n",
        "        if (t.line == 0) \{\n            bison_refuse(p, \"a\")\n        \} else \{\n            bison_refuse(p, \"b\")\n        \}\n",
        "        if (t.line == 0) \{\n            debug(t.col)\n            bison_refuse(p, \"a\")\n        \}\n        debug(t.line)\n",
        "        for (i in range(2)) \{\n            debug(t.col + i)\n            bison_refuse(p, \"a\") if (i == 1)\n        \}\n"
    ]
    for (stmts in clean) {
        t |> equal(lint_refuse_issues("refuse_clean.das", stmts), "", stmts)
    }
}

[test(description = "positions = true without an on_error hook fails the compile: only the hook reads the position stack")]
def test_positions_arg(t : T?) {
    let tok = "enum Tok \{\n    NUM = 256\n\}\n"
    let src = replace(tok_module(tok), "lexer = lx)", "lexer = lx, positions = true)")
    t |> has_issue(compile_issues("positions.das", src),
                   "[bison] positions = true keeps the stack's positions for the on_error hook, which needs on_error = fn")
}

[flex]
def sb_lex(var lx : FlexLexer) : bool {
    rule("[abcwz]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ ]+") {
    }
}

var private sb_calls : array<string>

//! takes the end of input in place of every refused token, logging the token it was handed
[unused_argument(p, expected)]
def sb_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    sb_calls |> push("{r.name}@{r.line}:{r.col}")
    return BisonAnswer(end_input = true)
}

[bison(tokens = CTok, lexer = sb_lex, on_error = sb_hook)]
def sb_most(var p : Parser) : string {
    rule("S", "'a' E") <| $(e : string) => "a{e}"
    rule("S", "'b' E 'z'") <| $(e : string) => "b{e}z"
    rule("E", "'c'") <| $() => "c"
    rule("E", "'c' 'w'") <| $() => "cw"
}

[bison(tokens = CTok, lexer = sb_lex, on_error = sb_hook, default_reduction = "consistent")]
def sb_consistent(var p : Parser) : string {
    rule("S", "'a' E") <| $(e : string) => "a{e}"
    rule("S", "'b' E 'z'") <| $(e : string) => "b{e}z"
    rule("E", "'c'") <| $() => "c"
    rule("E", "'c' 'w'") <| $() => "cw"
}

[bison(tokens = CTok, lexer = sb_lex, on_error = sb_hook, default_reduction = "accepting")]
def sb_accepting(var p : Parser) : string {
    rule("S", "'a' E") <| $(e : string) => "a{e}"
    rule("S", "'b' E 'z'") <| $(e : string) => "b{e}z"
    rule("E", "'c'") <| $() => "c"
    rule("E", "'c' 'w'") <| $() => "cw"
}

[test(description = "on_error: a substitution taken and then refused after reduces reports the original token at its own position with the default message, and the hook is called once for it - the same under most, consistent and accepting")]
def test_substitution_refused_later(t : T?) {
    for (parse in [@@sb_most, @@sb_consistent, @@sb_accepting]) {
        sb_calls |> clear()
        var p : Parser
        parser_open(p, "b c a", "x.txt")
        t |> equal(invoke(parse, p), "")
        t |> equal(p.err, "x.txt:1:5: unexpected 'a', expected one of: 'z', 'w'")
        t |> equal(join(sb_calls, " "), "'a'@1:5")
        t |> equal(text(p.lexer, p.lexer.tok), "a")
        t |> success(!p.pending)
    }
}

[test(description = "on_error: the token an end-of-input substitution leaves unread is pending - the next parse on the same parser begins with it; a caller that takes the token itself clears pending and the next parse reads on")]
def test_substitution_resume(t : T?) {
    oe_mode = "end"
    var p : Parser
    parser_open(p, "1 + 2 ) 3 + 4", "calc.txt")
    t |> equal(oe_most(p), "(1+2)")
    t |> success(p.pending)
    t |> equal(text(p.lexer, p.lexer.tok), ")")
    p.pending = false
    t |> equal(oe_most(p), "(3+4)")
    t |> success(!p.failed, p.err)
    t |> success(!p.pending)
    var q : Parser
    parser_open(q, "1 + 2 ) 3 + 4", "calc.txt")
    t |> equal(oe_most(q), "(1+2)")
    t |> equal(oe_most(q), "")
    t |> equal(q.err, "calc.txt:1:7: unexpected ')', expected one of: NUM, '('")
}

[bison(tokens = AlTok, lexer = al_scan)]
def al_refusing(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) : int {
        bison_refuse(p, "no nine") if (n.value == 9)
        return n.value
    }
    rule("f", "'(' e ')'")
}

[test(description = "every return of the driver moves the kept stacks back: after a parse the lexer fails and after one an action refuses, both deeper than the warm-up, a good parse no deeper allocates nothing")]
def test_no_allocation_after_failures(t : T?) {
    var good : AlParser
    al_open(good, repeat("(", 80) + "1 + 2" + repeat(")", 80))
    t |> equal(al_count(good, @@al_refusing).value, 3)
    t |> equal(al_count(good, @@al_refusing).blocks, 0ul)
    var lexfail : AlParser
    al_open(lexfail, repeat("(", 80) + "1 + !")
    al_count(lexfail, @@al_refusing)
    t |> equal(lexfail.err, "bad byte")
    t |> equal(al_count(good, @@al_refusing).blocks, 0ul)
    var refused : AlParser
    al_open(refused, repeat("(", 80) + "1 + 9")
    al_count(refused, @@al_refusing)
    t |> equal(refused.err, "1:83: no nine")
    t |> equal(al_count(good, @@al_refusing).blocks, 0ul)
}

[test(description = "a parse context the caller holds: make_al_calc_stacks(0) makes one, al_calc_with parses over it; two contexts alternating between a flat and a deep input each allocate nothing after their warm-up; a nested parse over its own context allocates nothing after warm-up, while one over the global context grows its stacks on every call; make_al_calc_stacks(N) reserves N entries per stack, so a first parse that fits allocates nothing")]
def test_parse_context(t : T?) {
    var flat, deep : AlParser
    al_open(flat, repeat("1 + 2 * 3 + ", 100) + "(4)")
    al_open(deep, repeat("(", 100) + "7" + repeat(")", 100))
    var c1 <- make_al_calc_stacks(0)
    var c2 <- make_al_calc_stacks(0)
    for (round in range(3)) {
        flat.lexer.pos = 0
        let b1 = heap_allocation_count()
        t |> equal(al_calc_with(flat, c1), 704)
        let a1 = heap_allocation_count() - b1
        deep.lexer.pos = 0
        let b2 = heap_allocation_count()
        t |> equal(al_calc_with(deep, c2), 7)
        let a2 = heap_allocation_count() - b2
        if (round > 0) {
            t |> equal(a1, 0ul)
            t |> equal(a2, 0ul)
        }
    }
    var p : AlParser
    al_open(p, "2 * @ + 3")
    p.nested = repeat("(", 30) + "4 + 5" + repeat(")", 30)
    al_own_context = true
    t |> equal(al_count(p, @@al_calc).value, 21)
    let own = al_count(p, @@al_calc)
    al_own_context = false
    t |> equal(own.value, 21)
    t |> equal(own.blocks, 0ul)
    al_count(p, @@al_calc)
    t |> success(al_count(p, @@al_calc).blocks > 0ul, "a nested parse over the global context grows its stacks")
    var reserved <- make_al_calc_stacks(600)
    var r : AlParser
    al_open(r, repeat("(", 290) + "7" + repeat(")", 290))
    let before = heap_allocation_count()
    let v = al_calc_with(r, reserved)
    let first = heap_allocation_count() - before
    t |> equal(v, 7)
    t |> equal(first, 0ul)
}

var private lz_mode = ""
var private lz_log : array<string>

//! the on_error hook of the `lz_*` grammars, by `lz_mode`: the end of input in place of the refused
//! token when `takes_end` says it is expected - reading the expected set first under "read" - or the
//! default message, logging whether `takes_end` agrees with the expected set under "check"; under
//! "trace" logging the token's name and `takes_end`
[unused_argument(p)]
def lz_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    if (lz_mode == "check") {
        var inscope want <- invoke(expected)
        lz_log |> push("{r.name} {r.takes_end} {find_index(want, r.eof) >= 0}")
        return BisonAnswer()
    } elif (lz_mode == "trace") {
        lz_log |> push("{r.name} {r.takes_end}")
    } elif (lz_mode == "read") {
        var inscope want <- invoke(expected)
    }
    return BisonAnswer(end_input = r.takes_end)
}

[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook)]
def lz_narrow(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

// `lz_narrow` with 52 more terminals, letters no input holds
[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook)]
def lz_wide(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("term", "'(' 'a' 'b' 'c' 'd' 'e' 'f' 'g' 'h' 'i' 'j' 'k' 'l' 'm' 'n' 'o' 'p' 'q' 'r' 's' 't' 'u' 'v' 'w' 'x' 'y' 'z' ')'") <| $() => "letters"
    rule("term", "'(' 'A' 'B' 'C' 'D' 'E' 'F' 'G' 'H' 'I' 'J' 'K' 'L' 'M' 'N' 'O' 'P' 'Q' 'R' 'S' 'T' 'U' 'V' 'W' 'X' 'Y' 'Z' ')'") <| $() => "LETTERS"
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook, default_reduction = "consistent")]
def lz_consistent(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook, default_reduction = "accepting")]
def lz_accepting(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

//! runs `parse` with the hook in `mode` over `src`: its value or error, then the hook's log
def lz_run(parse : function<(var p : Parser) : string>; mode, src : string) : string {
    lz_mode = mode
    lz_log |> clear()
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let what = p.failed ? p.err : v
    return "{what} | {join(lz_log, "; ")}"
}

//! the hook's log of a parse of `src` by `parse` with the hook in "check" mode
def lz_check(parse : function<(var p : Parser) : string>; src : string) : string {
    lz_mode = "check"
    lz_log |> clear()
    var p : Parser
    parser_open(p, src, "calc.txt")
    invoke(parse, p)
    return join(lz_log, "; ")
}

//! the heap blocks the second of two parses of `src` by `parse` with the hook in `mode` allocates,
//! the first having grown the kept stacks, and the second's value or error
def lz_blocks(parse : function<(var p : Parser) : string>; mode, src : string) : tuple<blocks : uint64; what : string> {
    lz_mode = mode
    var p1 : Parser
    parser_open(p1, src, "calc.txt")
    invoke(parse, p1)
    var p : Parser
    parser_open(p, src, "calc.txt")
    let before = heap_allocation_count()
    let v = invoke(parse, p)
    let blocks = heap_allocation_count() - before
    return (blocks = blocks, what = p.failed ? p.err : v)
}

[test(description = "on_error: takes_end is whether the end of input is in the expected set the hook can ask for - on a token refused where the input could end and where it could not, at the end of input, under most, consistent and accepting")]
def test_on_error_takes_end(t : T?) {
    for (parse in [@@lz_narrow, @@lz_wide, @@lz_consistent, @@lz_accepting]) {
        t |> equal(lz_check(parse, "1 + 2 3"), "NUM true true")
        t |> equal(lz_check(parse, "1 + * 3"), "'*' false false")
        t |> equal(lz_check(parse, "1 *"), "end of input false false")
        t |> equal(lz_check(parse, "1 2"), "NUM true true")
        t |> equal(lz_run(parse, "takes", "1 + 2 * 3 ) 4"), "(1+(2*3)) | ")
        t |> success(starts_with(lz_run(parse, "takes", "1 + * 3"), "calc.txt:1:5: unexpected '*', expected one of: NUM"))
    }
}

// `lz_narrow` ending a parse before a token the end of input can stand for, the hook left for real errors
[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook, end_before = true)]
def eb_narrow(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook, end_before = true, default_reduction = "consistent")]
def eb_consistent(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook, end_before = true, default_reduction = "accepting")]
def eb_accepting(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

// `eb_narrow` with no hook at all, counting its operations
[bison(tokens = CTok, lexer = calc_lex, end_before = true, counters = true)]
def eb_counted(var p : Parser) : string {
    rule("expr", "expr '+' term") <| $(a, b : string) => "({a}+{b})"
    rule("expr", "term") <| $(a : string) => a
    rule("term", "term '*' NUM") <| $(a : string; n : FlexToken) => "({a}*{text(p.lexer, n)})"
    rule("term", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    root("expr")
}

//! two parses of `src` by `parse` on one parser with the hook in `mode`: each one's value or error,
//! its pending mark and held token, then the hook's log
def eb_run(parse : function<(var p : Parser) : string>; mode, src : string) : string {
    lz_mode = mode
    lz_log |> clear()
    var p : Parser
    parser_open(p, src, "calc.txt")
    var out : array<string>
    out |> reserve(2)
    for (_ in range(2)) {
        let v = invoke(parse, p)
        out |> push("{p.failed ? p.err : v} {p.pending} {text(p.lexer, p.lexer.tok)}")
        break if (p.failed)
    }
    return "{join(out, " / ")} | {join(lz_log, "; ")}"
}

[test(description = "end_before = true ends a parse before a token the end of input can stand for as the hook's end_input answer does - the same values, errors, pending token and next parse - without calling the hook there; every other refusal still calls it with the same record, under most, consistent and accepting")]
def test_end_before_is_end_input(t : T?) {
    let pairs <- [(@@lz_narrow, @@eb_narrow), (@@lz_consistent, @@eb_consistent), (@@lz_accepting, @@eb_accepting)]
    for (pair in pairs) {
        for (src in ["1 + 2 3", "1 + 2 * 3 ) 4", "1 2", "1 + 2 ) 3 + 4", "1 + 2 ) + 3", "1 + * 3", "1 *"]) {
            let hooked = eb_run(pair._0, "trace", src)
            let ended = eb_run(pair._1, "trace", src)
            let cut_h = find(hooked, " | ")
            let cut_e = find(ended, " | ")
            t |> equal(slice(ended, 0, cut_e), slice(hooked, 0, cut_h), src)
            var inscope calls <- [for (c in split(slice(hooked, cut_h + 3), "; ")); c; where !ends_with(c, " true")]
            t |> equal(slice(ended, cut_e + 3), join(calls, "; "), "the hook calls but the ends '{src}'")
        }
    }
    t |> equal(eb_run(@@eb_narrow, "trace", "1 + 2 ) 3 + 4"),
               "(1+2) true ) / calc.txt:1:7: unexpected token kind 41, expected one of: NUM false ) | token kind 41 false")
}

[test(description = "end_before = true: a parse ended before a token counts as ends_before, not as a refusal, and builds no record; a real error is one refusal; a grammar without the argument keeps no probe; without a hook the end before a token still leaves it pending")]
def test_end_before_counts(t : T?) {
    var ctx <- make_eb_counted_stacks(0)
    var p : Parser
    parser_open(p, "1 + 2 3", "calc.txt")
    t |> equal(eb_counted_with(p, ctx), "(1+2)")
    t |> success(p.pending && !p.failed)
    t |> equal(ctx.counts[int(BisonCount.refusals)], 0l)
    t |> equal(ctx.counts[int(BisonCount.ends_before)], 1l)
    t |> equal(ctx.counts[int(BisonCount.accepts)], 1l)
    t |> success(!(typeinfo has_field<bison`refusal>(ctx)), "no refusal record without a hook")
    t |> success(typeinfo has_field<bison`refusal>(make_lz_narrow_stacks(0)), "a hook's grammar keeps its record")
    t |> success(typeinfo has_field<bison`probe>(ctx), "end_before keeps its probe in the context")
    t |> success(!(typeinfo has_field<bison`probe>(make_lz_narrow_stacks(0))), "a grammar without end_before keeps no probe")
    parser_open(p, "1 + * 3", "calc.txt")
    t |> equal(eb_counted_with(p, ctx), "")
    t |> equal(p.err, "calc.txt:1:5: unexpected '*', expected one of: NUM")
    t |> equal(ctx.counts[int(BisonCount.refusals)], 1l)
    t |> equal(ctx.counts[int(BisonCount.ends_before)], 1l)
}

//! one letter a token, its byte its kind
[flex]
def letter_lex(var lx : FlexLexer) : bool {
    rule("[a-z]") {
        lx |> emit(first_character(text(lx)))
    }
    rule(" +") {
    }
}

// a grammar whose LALR merge puts an end-of-input action in a state the token after 'a' 'c' cannot
// end in: under accepting defaults, 'a' 'c' 'w' takes the end of input before 'w' and then refuses it;
// with end_before and no hook
[bison(tokens = CTok, lexer = letter_lex, end_before = true, default_reduction = "accepting", counters = true)]
def ebm_plain(var p : Parser) : string {
    rule("S", "'a' K 'x'") <| $(k : string) => "a{k}x"
    rule("S", "'a' B") <| $(b : string) => "a{b}"
    rule("S", "'b' A 'w'") <| $(a : string) => "b{a}w"
    rule("S", "'b' B 'q'") <| $(b : string) => "b{b}q"
    rule("S", "'e' K") <| $(k : string) => "e{k}"
    rule("K", "A") <| $(a : string) => "K{a}"
    rule("A", "'c'") <| $() => "A"
    rule("B", "'c'") <| $() => "B"
    root("S")
}

// `ebm_plain` with end_before and the `lz_hook`
[bison(tokens = CTok, lexer = letter_lex, on_error = lz_hook, end_before = true, default_reduction = "accepting")]
def ebm_hooked(var p : Parser) : string {
    rule("S", "'a' K 'x'") <| $(k : string) => "a{k}x"
    rule("S", "'a' B") <| $(b : string) => "a{b}"
    rule("S", "'b' A 'w'") <| $(a : string) => "b{a}w"
    rule("S", "'b' B 'q'") <| $(b : string) => "b{b}q"
    rule("S", "'e' K") <| $(k : string) => "e{k}"
    rule("K", "A") <| $(a : string) => "K{a}"
    rule("A", "'c'") <| $() => "A"
    rule("B", "'c'") <| $() => "B"
    root("S")
}

// `ebm_plain` with the `lz_hook` alone: the hook's end_input answer takes the end of input
[bison(tokens = CTok, lexer = letter_lex, on_error = lz_hook, default_reduction = "accepting")]
def ebm_old(var p : Parser) : string {
    rule("S", "'a' K 'x'") <| $(k : string) => "a{k}x"
    rule("S", "'a' B") <| $(b : string) => "a{b}"
    rule("S", "'b' A 'w'") <| $(a : string) => "b{a}w"
    rule("S", "'b' B 'q'") <| $(b : string) => "b{b}q"
    rule("S", "'e' K") <| $(k : string) => "e{k}"
    rule("K", "A") <| $(a : string) => "K{a}"
    rule("A", "'c'") <| $() => "A"
    rule("B", "'c'") <| $() => "B"
    root("S")
}

[test(description = "end_before = true without a hook: a parse that took the end of input before a token and then cannot take it reports the original token at its position, as the hook path and end_before with a hook do; it counts one refusal and no ends_before - ends_before counts parses that ended")]
def test_end_before_refused_after_end(t : T?) {
    let want = "calc.txt:1:5: unexpected 'w', expected one of: 'x', end of input"
    t |> equal(eb_run(@@ebm_plain, "takes", "a c w"), "{want} false w | ")
    t |> equal(eb_run(@@ebm_hooked, "takes", "a c w"), "{want} false w | ")
    t |> equal(eb_run(@@ebm_old, "takes", "a c w"), "{want} false w | ")
    for (src in ["a c x", "a c", "b c w", "e c"]) {
        let plain = eb_run(@@ebm_plain, "takes", src)
        t |> equal(plain, eb_run(@@ebm_hooked, "takes", src), src)
        t |> equal(plain, eb_run(@@ebm_old, "takes", src), src)
    }
    t |> equal(eb_run(@@ebm_plain, "takes", "a c x"), "aKAx false x / calc.txt:1:6: unexpected end of input, expected one of: 'a', 'b', 'e' false x | ")
    var ctx <- make_ebm_plain_stacks(0)
    var p : Parser
    parser_open(p, "a c w", "calc.txt")
    t |> equal(ebm_plain_with(p, ctx), "")
    t |> equal(p.err, want)
    t |> equal(ctx.counts[int(BisonCount.refusals)], 1l)
    t |> equal(ctx.counts[int(BisonCount.ends_before)], 0l)
    parser_open(p, "a c b", "calc.txt")
    t |> equal(ebm_plain_with(p, ctx), "aB")
    t |> success(p.pending && !p.failed)
    t |> equal(ctx.counts[int(BisonCount.ends_before)], 1l)
}

// the end of input taken from the stack the token was read on, not from the top it reduced to:
// after 'a', the default reduction is `A ::= 'a'` (two lookaheads against B's one), taken on the
// known terminal 'y', which is refused at the top it leaves, where only 'x' and 'z' go on
[bison(tokens = CTok, lexer = letter_lex, end_before = true, counters = true)]
def ebr_plain(var p : Parser) : string {
    rule("S", "A 'x'") <| $(a : string) => "Ax"
    rule("S", "A 'z'") <| $(a : string) => "Az"
    rule("S", "'y'") <| $() => "y"
    rule("S", "B") <| $(b : string) => "B"
    rule("A", "'a'") <| $() => "a"
    rule("B", "'a'") <| $() => "a"
    root("S")
}

// `ebr_plain` with end_before and the `lz_hook`
[bison(tokens = CTok, lexer = letter_lex, on_error = lz_hook, end_before = true)]
def ebr_hooked(var p : Parser) : string {
    rule("S", "A 'x'") <| $(a : string) => "Ax"
    rule("S", "A 'z'") <| $(a : string) => "Az"
    rule("S", "'y'") <| $() => "y"
    rule("S", "B") <| $(b : string) => "B"
    rule("A", "'a'") <| $() => "a"
    rule("B", "'a'") <| $() => "a"
    root("S")
}

// `ebr_plain` with the `lz_hook` alone
[bison(tokens = CTok, lexer = letter_lex, on_error = lz_hook)]
def ebr_old(var p : Parser) : string {
    rule("S", "A 'x'") <| $(a : string) => "Ax"
    rule("S", "A 'z'") <| $(a : string) => "Az"
    rule("S", "'y'") <| $() => "y"
    rule("S", "B") <| $(b : string) => "B"
    rule("A", "'a'") <| $() => "a"
    rule("B", "'a'") <| $() => "a"
    root("S")
}

[test(description = "end_before = true when the end of input is taken from the stack the token was read on but not from the top the driver reached: the default message at the token, the hook path's text, the hook not called - as a hook answering end_input on takes_end would end it; one refusal; accepted input through the same grammar keeps its values; a good parse after the failure allocates nothing")]
def test_end_before_refused_at_top(t : T?) {
    let want = "calc.txt:1:3: unexpected 'y', expected one of: 'x', 'z', end of input"
    t |> equal(eb_run(@@ebr_plain, "takes", "a y"), "{want} false y | ")
    t |> equal(eb_run(@@ebr_old, "takes", "a y"), "{want} false y | ")
    t |> equal(eb_run(@@ebr_hooked, "trace", "a y"), "{want} false y | ")
    t |> equal(eb_run(@@ebr_old, "trace", "a y"), "{want} false y | 'y' true")
    var ctx <- make_ebr_plain_stacks(0)
    var p : Parser
    for (src in ["a x", "a"]) {
        parser_open(p, src, "calc.txt")
        t |> equal(ebr_plain_with(p, ctx), src == "a" ? "B" : "Ax")
        t |> success(!p.failed, p.err)
    }
    parser_open(p, "a y", "calc.txt")
    t |> equal(ebr_plain_with(p, ctx), "")
    t |> equal(p.err, want)
    t |> equal(ctx.counts[int(BisonCount.refusals)], 1l)
    t |> equal(ctx.counts[int(BisonCount.ends_before)], 0l)
    parser_open(p, "a x", "calc.txt")
    let before = heap_allocation_count()
    t |> equal(ebr_plain_with(p, ctx), "Ax")
    t |> equal(heap_allocation_count() - before, 0ul)
}

// an empty rule whose action refuses at its own position, reduced on the end of input that stands
// for 'b' after 'a': with end_before
[bison(tokens = CTok, lexer = letter_lex, end_before = true, default_reduction = "accepting")]
def ebe_plain(var p : Parser) : string {
    rule("S", "'a' E") <| $(e : string) => "a{e}"
    rule("S", "'b'") <| $() => "b"
    rule("E", "") <| $() : string {
        bison_refuse(p, "empty")
        return "E"
    }
    root("S")
}

// `ebe_plain` with the `lz_hook` alone
[bison(tokens = CTok, lexer = letter_lex, on_error = lz_hook, default_reduction = "accepting")]
def ebe_old(var p : Parser) : string {
    rule("S", "'a' E") <| $(e : string) => "a{e}"
    rule("S", "'b'") <| $() => "b"
    rule("E", "") <| $() : string {
        bison_refuse(p, "empty")
        return "E"
    }
    root("S")
}

[test(description = "end_before = true: an empty rule reduced on the end of input that stands for a held token takes the lexer's position, past the held token, as after the hook's end_input answer")]
def test_end_before_empty_rule_at(t : T?) {
    t |> equal(eb_run(@@ebe_plain, "takes", "a  b"), "calc.txt:1:5: empty false b | ")
    t |> equal(eb_run(@@ebe_old, "takes", "a  b"), "calc.txt:1:5: empty false b | ")
}

//! the heap bytes ten parses of `src` by `parse` leave behind, each parser deleted after its parse
def leak_bytes(parse : function<(var p : Parser) : string>; src : string) : uint64 {
    lz_mode = "takes"
    let before = heap_bytes_allocated()
    for (_ in range(10)) {
        var q : Parser
        parser_open(q, src, "calc.txt")
        invoke(parse, q)
        unsafe {
            delete q
        }
    }
    return heap_bytes_allocated() - before
}

[test(description = "a refusal worded by the default message frees its expected set: ten refused parses - without a hook, on the hook path, after end_before took the end of input, and at a top the read-time stack's end does not reach - leave the heap as ten accepted parses of the same grammar do, the lexer's share alone")]
def test_refusal_frees_expected(t : T?) {
    let cases <- [(@@eb_counted, "1 + * 3", "1 + 2"), (@@lz_narrow, "1 + * 3", "1 + 2"), (@@ebm_plain, "a c w", "a c b"),
                  (@@ebr_plain, "a y", "a x")]
    for (c in cases) {
        leak_bytes(c._0, c._1)
        leak_bytes(c._0, c._2)
        t |> equal(leak_bytes(c._0, c._1), leak_bytes(c._0, c._2), c._1)
    }
}

//! the heap blocks and strings `calc_lex` allocates scanning `src` to its end
def calc_lex_allocs(src : string) : tuple<blocks : uint64; strings : uint64> {
    var lx : FlexLexer
    flex_open(lx, src, "calc.txt")
    let blocks = heap_allocation_count()
    let strings = string_heap_allocation_count()
    while (calc_lex(lx)) {
        pass
    }
    return (blocks = heap_allocation_count() - blocks, strings = string_heap_allocation_count() - strings)
}

//! the heap blocks and strings the second of two parses of `src` by `parse` allocates, the first
//! having warmed the context, with the hook in "takes" mode, which allocates nothing
def eb_allocs(parse : function<(var p : Parser) : string>; src : string) : tuple<blocks : uint64; strings : uint64; what : string> {
    lz_mode = "takes"
    var p1 : Parser
    parser_open(p1, src, "calc.txt")
    invoke(parse, p1)
    var p : Parser
    parser_open(p, src, "calc.txt")
    let blocks = heap_allocation_count()
    let strings = string_heap_allocation_count()
    let v = invoke(parse, p)
    return (blocks = heap_allocation_count() - blocks, strings = string_heap_allocation_count() - strings,
            what = p.failed ? p.err : v)
}

[test(description = "end_before = true allocates nothing for a parse it ends before a token once the context is warm, the hook allocating nothing either: the heap blocks and strings of the parse ended before ')' are those of the same parse ended at the end of input, the actions' own strings, the walk's probe kept in the context")]
def test_end_before_allocates_nothing(t : T?) {
    for (parse in [@@eb_narrow, @@eb_consistent, @@eb_accepting]) {
        let ended = eb_allocs(parse, "1 + 2 * 3 ) 4")
        let whole = eb_allocs(parse, "1 + 2 * 3")
        t |> equal(ended.what, "(1+(2*3))")
        t |> equal(whole.what, "(1+(2*3))")
        let lexer = calc_lex_allocs(")")
        t |> equal(ended.strings, whole.strings + lexer.strings)
        t |> equal(ended.blocks, whole.blocks + lexer.blocks)
    }
}

[test(description = "a refusal names a kind the grammar does not know from the names emitted once per kind: on a warm context a parse whose refusal record names the unknown ')' builds the strings of the same parse without it, the actions' own, and the default message's text reads token kind N")]
def test_refusal_builds_no_name(t : T?) {
    lz_mode = "takes"
    let refused = lz_blocks_strings(@@lz_narrow, "1 + 2 ) 3")
    let whole = lz_blocks_strings(@@lz_narrow, "1 + 2")
    t |> equal(refused.what, "(1+2)")
    t |> equal(refused.strings, whole.strings + calc_lex_allocs(")").strings)
    lz_mode = "check"
    var q : Parser
    parser_open(q, "1 ) 3", "calc.txt")
    lz_narrow(q)
    t |> equal(q.err, "calc.txt:1:3: unexpected token kind 41, expected one of: '+', '*', end of input")
}

//! the strings the second of two parses of `src` by `parse` allocates, with the hook in its current mode
def lz_blocks_strings(parse : function<(var p : Parser) : string>; src : string) : tuple<strings : uint64; what : string> {
    var p1 : Parser
    parser_open(p1, src, "calc.txt")
    invoke(parse, p1)
    var p : Parser
    parser_open(p, src, "calc.txt")
    let strings = string_heap_allocation_count()
    let v = invoke(parse, p)
    return (strings = string_heap_allocation_count() - strings, what = p.failed ? p.err : v)
}

[test(description = "on_error: the driver builds the expected set only when the hook asks for it - a parse ended by an end-of-input substitution allocates as many heap blocks with 52 more terminals as without them when the hook reads only takes_end, while a hook that reads the set allocates more with them, a stack copy per terminal")]
def test_on_error_expected_lazy(t : T?) {
    let narrow = lz_blocks(@@lz_narrow, "takes", "1 + 2 ) 3")
    let wide = lz_blocks(@@lz_wide, "takes", "1 + 2 ) 3")
    t |> equal(narrow.what, "(1+2)")
    t |> equal(wide.what, "(1+2)")
    t |> equal(wide.blocks, narrow.blocks)
    let narrow_read = lz_blocks(@@lz_narrow, "read", "1 + 2 ) 3")
    let wide_read = lz_blocks(@@lz_wide, "read", "1 + 2 ) 3")
    t |> equal(wide_read.what, "(1+2)")
    t |> success(wide_read.blocks >= narrow_read.blocks + 52ul, "{wide_read.blocks} vs {narrow_read.blocks}")
}

// sums with int values, so a parse ended by an end-of-input substitution allocates no value
[bison(tokens = CTok, lexer = calc_lex, on_error = lz_hook)]
def rr_sum(var p : Parser) : int {
    rule("expr", "expr '+' NUM") <| $(a : int; n : FlexToken) => a + to_int(text(p.lexer, n))
    rule("expr", "NUM") <| $(n : FlexToken) => to_int(text(p.lexer, n))
    root("expr")
}

[test(description = "on_error: the refusal record is the parse context's, rewritten in place - once the context is warm, a parse ended by an end-of-input substitution allocates no heap block for it")]
def test_refusal_record_reused(t : T?) {
    lz_mode = "takes"
    for (round in range(3)) {
        var p : Parser
        parser_open(p, "1 + 2 + 3 ) 4", "calc.txt")
        let before = heap_allocation_count()
        let v = rr_sum(p)
        let blocks = heap_allocation_count() - before
        t |> equal(v, 6)
        t |> success(p.pending, "the refused token is left pending")
        t |> equal(blocks, 0ul) if (round > 0)
    }
}

[test(description = "on_error: a refusal after a deeper one over the same context is handed only its own stacks - the record's arrays keep the deeper one's capacity, not its entries")]
def test_refusal_record_after_deeper(t : T?) {
    let fresh = oe_run(@@oe_most, "stacks", "1 )")
    let deep = oe_run(@@oe_most, "stacks", "1 + 2 * 3 * 4 + 5 * 6 )")
    t |> success(length(deep) > length(fresh), deep)
    t |> equal(oe_run(@@oe_most, "stacks", "1 )"), fresh)
    t |> equal(fresh, "calc.txt:1:3: ')' read on [ 0, 2] now [ 0, 1] | 1 | 2 | )")
}

[test(description = "the state and position stacks keep their length between parses and an integer top marks their use: after a deep parse over the same context, a shallow one gives the value, the action's refusal position and the hook's stacks a first parse gives")]
def test_stack_tops_after_deeper(t : T?) {
    let refused = oe_run(@@oe_most, "", "1 + ( 0 )")
    let stacks = oe_run(@@oe_most, "stacks", "2 * 3 )")
    let value = oe_run(@@oe_most, "end", "2 * 3 + 4 ) 5")
    t |> equal(refused, "calc.txt:1:5: zero in parentheses | 0 | 5 | )")
    let deep = "1" + repeat(" + 2 * 3", 40) + " + ( 7 )"
    t |> success(!starts_with(oe_run(@@oe_most, "", deep), "calc.txt"), "the deep parse succeeds")
    t |> equal(oe_run(@@oe_most, "", "1 + ( 0 )"), refused)
    t |> equal(oe_run(@@oe_most, "stacks", "2 * 3 )"), stacks)
    t |> equal(oe_run(@@oe_most, "end", "2 * 3 + 4 ) 5"), value)
}

var private uc_mode = ""

//! the on_error hook of the `uc_*` grammars: under "log" the refusal's facts as the error text -
//! the token, both stacks, takes_end, the expected set; under "end" the end of input when it is expected
[unused_argument(p)]
def uc_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    if (uc_mode == "log") {
        let want = join([for (x in invoke(expected)); r.names[x]], ", ")
        return BisonAnswer(text = "{r.name} read on {r.read_states} now {r.states} end {r.takes_end} want {want}")
    }
    return BisonAnswer(end_input = r.takes_end)
}

// an expression ladder whose unit rules carry no action - each reduce by one moves no value - with
// refusals that read positions through the chains, and a root whose unit rule converts the value
[bison(tokens = CTok, lexer = calc_lex, on_error = uc_hook)]
def uc_free(var p : Parser) : string {
    rule("top", "expr") <| $(a : int) => "={a}"
    rule("expr", "expr '+' term") <| $(a, b : int) : int {
        bison_refuse(p, "zero term", 3) if (b == 0)
        return a + b
    }
    rule("expr", "term")
    rule("term", "term '*' unary") <| $(a, b : int) : int {
        bison_refuse(p, "zero factor", 3) if (b == 0)
        return a * b
    }
    rule("term", "unary")
    rule("unary", "'-' unary") <| $(a : int) => -a
    rule("unary", "post")
    rule("post", "prim")
    rule("post", "post '^'") <| $(a : int) => a * a
    rule("prim", "NUM") <| $(n : FlexToken) => to_int(text(p.lexer, n))
    rule("prim", "'(' expr ')'") <| $(a : int) => a
    root("top")
}

// `uc_free` with an action on every unit rule that passes its value on as `a + 0`, which the macro
// does not take for a pass-through - the reduce that moves it
[bison(tokens = CTok, lexer = calc_lex, on_error = uc_hook)]
def uc_moved(var p : Parser) : string {
    rule("top", "expr") <| $(a : int) => "={a}"
    rule("expr", "expr '+' term") <| $(a, b : int) : int {
        bison_refuse(p, "zero term", 3) if (b == 0)
        return a + b
    }
    rule("expr", "term") <| $(a : int) => a + 0
    rule("term", "term '*' unary") <| $(a, b : int) : int {
        bison_refuse(p, "zero factor", 3) if (b == 0)
        return a * b
    }
    rule("term", "unary") <| $(a : int) => a + 0
    rule("unary", "'-' unary") <| $(a : int) => -a
    rule("unary", "post") <| $(a : int) => a + 0
    rule("post", "prim") <| $(a : int) => a + 0
    rule("post", "post '^'") <| $(a : int) => a * a
    rule("prim", "NUM") <| $(n : FlexToken) => to_int(text(p.lexer, n))
    rule("prim", "'(' expr ')'") <| $(a : int) => a
    root("top")
}

//! the value or error of `parse` over `src` with the `uc_hook` in `mode`, and the token left
def uc_run(parse : function<(var p : Parser) : string>; mode, src : string) : string {
    uc_mode = mode
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let what = p.failed ? p.err : v
    return "{what} | {p.pending} | {text(p.lexer, p.lexer.tok)}"
}

[test(description = "unit reductions with no action move no value: an expression ladder whose unit rules have none gives the values, the converting root's text, the action refusals' positions read through the chains, and the hook's refused token, both stacks, takes_end and expected set of the same ladder with a pass-on action on every unit rule")]
def test_unit_reduce_free(t : T?) {
    let inputs <- [
        "1 + 2 * 3", "-(4 + 5) * 6 + 7", "((((8))))", "3 ^ ^ + 2 ^", "1 + 2 * (3 + 4 * (5 + 6)) + - - 7",
        "1 + 0", "2 * 3 + (0)", "4 * (5 + 0)", "6 * 0", "7 * -(0)",
        "1 + 2 )", "1 + * 3", "(1 + 2", "1 2", "-", ")", "1 + 2 * 3 ) 4", "(5) (6)"]
    for (mode in ["log", "end"]) {
        for (src in inputs) {
            t |> equal(uc_run(@@uc_free, mode, src), uc_run(@@uc_moved, mode, src))
        }
    }
    t |> equal(uc_run(@@uc_free, "log", "-(4 + 5) * 6 + 7"), "=-47 | false | 7")
    t |> equal(uc_run(@@uc_free, "log", "1 + 2 * (3 + 4 * (5 + 6)) + - - 7"), "=102 | false | 7")
    t |> equal(uc_run(@@uc_free, "log", "2 * 3 + (0)"), "calc.txt:1:9: zero term | false | )")
    t |> equal(uc_run(@@uc_free, "log", "7 * -(0)"), "calc.txt:1:5: zero factor | false | )")
    t |> equal(uc_run(@@uc_free, "end", "1 + 2 * 3 ) 4"), "=7 | true | )")
    t |> success(starts_with(uc_run(@@uc_free, "log", "1 + * 3"), "calc.txt:1:5: '*' read on"), "a refusal inside a chain")
}

// lists - values that own heap data - passed up a unit chain with no action, by its shared stack
[bison(tokens = CTok, lexer = calc_lex)]
def uh_free(var p : Parser) : int {
    rule("top", "wrap") <| $(var l : array<int>) : int {
        bison_refuse(p, "empty", 1) if (length(l) > 3 && l[3] == 0)
        let v = length(l) * 100 + l[length(l) - 1]
        delete l
        return v
    }
    rule("wrap", "list")
    rule("wrap", "'(' wrap ')'") <| $(var l : array<int>) : array<int> {
        l |> push(-1)
        return <- l
    }
    rule("list", "list '+' NUM") <| $(var l : array<int>; n : FlexToken) : array<int> {
        l |> push(to_int(text(p.lexer, n)))
        return <- l
    }
    rule("list", "NUM") <| $(n : FlexToken) => [to_int(text(p.lexer, n))]
    root("top")
}

// `uh_free` with an action on its unit rule that moves the list on
[bison(tokens = CTok, lexer = calc_lex)]
def uh_moved(var p : Parser) : int {
    rule("top", "wrap") <| $(var l : array<int>) : int {
        bison_refuse(p, "empty", 1) if (length(l) > 3 && l[3] == 0)
        let v = length(l) * 100 + l[length(l) - 1]
        delete l
        return v
    }
    rule("wrap", "list") <| $(var l : array<int>) : array<int> {
        return <- l
    }
    rule("wrap", "'(' wrap ')'") <| $(var l : array<int>) : array<int> {
        l |> push(-1)
        return <- l
    }
    rule("list", "list '+' NUM") <| $(var l : array<int>; n : FlexToken) : array<int> {
        l |> push(to_int(text(p.lexer, n)))
        return <- l
    }
    rule("list", "NUM") <| $(n : FlexToken) => [to_int(text(p.lexer, n))]
    root("top")
}

//! the value or error of `parse` over `src`
def uh_run(parse : function<(var p : Parser) : int>; src : string) : string {
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let out = p.failed ? p.err : "{v}"
    unsafe {
        delete p
    }
    return out
}

//! the live heap bytes one round of `uh_run` over `inputs` leaves, and its answers
def uh_round(parse : function<(var p : Parser) : int>; inputs : array<string>) : tuple<bytes : uint64; got : string> {
    var inscope answers : array<string>
    answers |> resize(length(inputs))
    let before = heap_bytes_allocated()
    for (i, src in count(), inputs) {
        answers[i] = uh_run(parse, src)
    }
    let bytes = heap_bytes_allocated() - before
    return (bytes = bytes, got = join(answers, "; "))
}

[test(description = "unit reductions with no action over values that own heap data: the lists reach the root whole, and parses that accept, fail on a token, and fail in an action with lists left in their slots hold the heap as the same grammar does with a moving action on the unit rule - nothing leaked, nothing freed twice - and after the first round every round over the reused context leaves the live heap where it was (0 bytes), so what failed parses leave in slots is finalized, not piled up")]
def test_unit_reduce_heap_values(t : T?) {
    let inputs <- ["1 + 2 + 3", "((4 + 5))", "1 + 2 + 3 + 0", "1 + + 2", "((1 + 2 + 3 + 0))", "(((7"]
    let want = "303; 399; calc.txt:1:1: empty; calc.txt:1:5: unexpected '+', expected one of: NUM; calc.txt:1:1: empty; calc.txt:1:5: unexpected end of input, expected one of: ')', '+'"
    var last = 0ul
    for (round in range(4)) {
        let free = uh_round(@@uh_free, inputs)
        let moved = uh_round(@@uh_moved, inputs)
        t |> equal(free.got, want)
        t |> equal(moved.got, want)
        t |> equal(free.bytes, moved.bytes) if (round > 0)
        t |> equal(free.bytes, last) if (round > 1)
        t |> equal(free.bytes, 0ul) if (round > 0)
        t |> equal(moved.bytes, 0ul) if (round > 0)
        last = free.bytes
    }
}

// an empty production whose position an action reads through `k`: `'-' opt NUM` refuses a zero
// at `opt`, an empty one's position the held token's
[bison(tokens = CTok, lexer = calc_lex)]
def ep_list(var p : Parser) : string {
    rule("list", "item") <| $(a : string) => a
    rule("list", "list item") <| $(a, b : string) => "{a} {b}"
    rule("item", "NUM") <| $(n : FlexToken) => text(p.lexer, n)
    rule("item", "'(' list ')'") <| $(a : string) => "({a})"
    rule("item", "'-' opt NUM") <| $(o : string; n : FlexToken) : string {
        bison_refuse(p, "zero after {o}", 2) if (text(p.lexer, n) == "0")
        return "-{o}{text(p.lexer, n)}"
    }
    rule("opt", "") <| $() => "none"
    rule("opt", "'+'") <| $() => "plus"
    root("list")
}

//! the value or error of `ep_list` over `src`
def ep_run(src : string) : string {
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = ep_list(p)
    return p.failed ? p.err : v
}

[test(description = "an empty right-hand side's position is written into the slot it takes, which a deeper construct earlier in the parse left holding another position: an action reading it through k gets the held token's")]
def test_empty_rhs_position_slot(t : T?) {
    t |> equal(ep_run("- 0"), "calc.txt:1:3: zero after none")
    t |> equal(ep_run("((1 2 (3 4))) - 0"), "calc.txt:1:17: zero after none")
    t |> equal(ep_run("((1 2 (3 4))) - + 0"), "calc.txt:1:17: zero after plus")
    t |> equal(ep_run("((1 2 (3 4))) - 5"), "((1 2 (3 4))) -none5")
}

[test(description = "the stack a refusal hands the hook as now holds the states below the integer top only, not what a deeper construct earlier in the parse left in the array above it")]
def test_refusal_now_below_top(t : T?) {
    let got = uc_run(@@uc_free, "log", "((1 + 2 * 3 * - - 4)) )")
    t |> equal(got, uc_run(@@uc_moved, "log", "((1 + 2 * 3 * - - 4)) )"))
    t |> equal(got, "calc.txt:1:23: ')' read on [ 0, 6] now [ 0, 1] end true want '+', '*', '^', end of input | false | )")
}

var private dt_log : array<int>

//! production `k`'s action of `dt_chain`: logs `k`, passes the value on
def dt_seen(k, v : int) : int {
    dt_log |> push(k)
    return v
}

// a chain of 300 productions, each the unit production of the one before: one NUM reduces by every
// production once, in order, and each action logs its own number
[bison(tokens = CTok, lexer = calc_lex)]
def dt_chain(var p : Parser) : int {  // nolint:STYLE038 - a grammar is one rule list by construction
    rule("n0", "NUM") <| $(n : FlexToken) => dt_seen(0, to_int(text(p.lexer, n)))
    rule("n1", "n0") <| $(a : int) => dt_seen(1, a)
    rule("n2", "n1") <| $(a : int) => dt_seen(2, a)
    rule("n3", "n2") <| $(a : int) => dt_seen(3, a)
    rule("n4", "n3") <| $(a : int) => dt_seen(4, a)
    rule("n5", "n4") <| $(a : int) => dt_seen(5, a)
    rule("n6", "n5") <| $(a : int) => dt_seen(6, a)
    rule("n7", "n6") <| $(a : int) => dt_seen(7, a)
    rule("n8", "n7") <| $(a : int) => dt_seen(8, a)
    rule("n9", "n8") <| $(a : int) => dt_seen(9, a)
    rule("n10", "n9") <| $(a : int) => dt_seen(10, a)
    rule("n11", "n10") <| $(a : int) => dt_seen(11, a)
    rule("n12", "n11") <| $(a : int) => dt_seen(12, a)
    rule("n13", "n12") <| $(a : int) => dt_seen(13, a)
    rule("n14", "n13") <| $(a : int) => dt_seen(14, a)
    rule("n15", "n14") <| $(a : int) => dt_seen(15, a)
    rule("n16", "n15") <| $(a : int) => dt_seen(16, a)
    rule("n17", "n16") <| $(a : int) => dt_seen(17, a)
    rule("n18", "n17") <| $(a : int) => dt_seen(18, a)
    rule("n19", "n18") <| $(a : int) => dt_seen(19, a)
    rule("n20", "n19") <| $(a : int) => dt_seen(20, a)
    rule("n21", "n20") <| $(a : int) => dt_seen(21, a)
    rule("n22", "n21") <| $(a : int) => dt_seen(22, a)
    rule("n23", "n22") <| $(a : int) => dt_seen(23, a)
    rule("n24", "n23") <| $(a : int) => dt_seen(24, a)
    rule("n25", "n24") <| $(a : int) => dt_seen(25, a)
    rule("n26", "n25") <| $(a : int) => dt_seen(26, a)
    rule("n27", "n26") <| $(a : int) => dt_seen(27, a)
    rule("n28", "n27") <| $(a : int) => dt_seen(28, a)
    rule("n29", "n28") <| $(a : int) => dt_seen(29, a)
    rule("n30", "n29") <| $(a : int) => dt_seen(30, a)
    rule("n31", "n30") <| $(a : int) => dt_seen(31, a)
    rule("n32", "n31") <| $(a : int) => dt_seen(32, a)
    rule("n33", "n32") <| $(a : int) => dt_seen(33, a)
    rule("n34", "n33") <| $(a : int) => dt_seen(34, a)
    rule("n35", "n34") <| $(a : int) => dt_seen(35, a)
    rule("n36", "n35") <| $(a : int) => dt_seen(36, a)
    rule("n37", "n36") <| $(a : int) => dt_seen(37, a)
    rule("n38", "n37") <| $(a : int) => dt_seen(38, a)
    rule("n39", "n38") <| $(a : int) => dt_seen(39, a)
    rule("n40", "n39") <| $(a : int) => dt_seen(40, a)
    rule("n41", "n40") <| $(a : int) => dt_seen(41, a)
    rule("n42", "n41") <| $(a : int) => dt_seen(42, a)
    rule("n43", "n42") <| $(a : int) => dt_seen(43, a)
    rule("n44", "n43") <| $(a : int) => dt_seen(44, a)
    rule("n45", "n44") <| $(a : int) => dt_seen(45, a)
    rule("n46", "n45") <| $(a : int) => dt_seen(46, a)
    rule("n47", "n46") <| $(a : int) => dt_seen(47, a)
    rule("n48", "n47") <| $(a : int) => dt_seen(48, a)
    rule("n49", "n48") <| $(a : int) => dt_seen(49, a)
    rule("n50", "n49") <| $(a : int) => dt_seen(50, a)
    rule("n51", "n50") <| $(a : int) => dt_seen(51, a)
    rule("n52", "n51") <| $(a : int) => dt_seen(52, a)
    rule("n53", "n52") <| $(a : int) => dt_seen(53, a)
    rule("n54", "n53") <| $(a : int) => dt_seen(54, a)
    rule("n55", "n54") <| $(a : int) => dt_seen(55, a)
    rule("n56", "n55") <| $(a : int) => dt_seen(56, a)
    rule("n57", "n56") <| $(a : int) => dt_seen(57, a)
    rule("n58", "n57") <| $(a : int) => dt_seen(58, a)
    rule("n59", "n58") <| $(a : int) => dt_seen(59, a)
    rule("n60", "n59") <| $(a : int) => dt_seen(60, a)
    rule("n61", "n60") <| $(a : int) => dt_seen(61, a)
    rule("n62", "n61") <| $(a : int) => dt_seen(62, a)
    rule("n63", "n62") <| $(a : int) => dt_seen(63, a)
    rule("n64", "n63") <| $(a : int) => dt_seen(64, a)
    rule("n65", "n64") <| $(a : int) => dt_seen(65, a)
    rule("n66", "n65") <| $(a : int) => dt_seen(66, a)
    rule("n67", "n66") <| $(a : int) => dt_seen(67, a)
    rule("n68", "n67") <| $(a : int) => dt_seen(68, a)
    rule("n69", "n68") <| $(a : int) => dt_seen(69, a)
    rule("n70", "n69") <| $(a : int) => dt_seen(70, a)
    rule("n71", "n70") <| $(a : int) => dt_seen(71, a)
    rule("n72", "n71") <| $(a : int) => dt_seen(72, a)
    rule("n73", "n72") <| $(a : int) => dt_seen(73, a)
    rule("n74", "n73") <| $(a : int) => dt_seen(74, a)
    rule("n75", "n74") <| $(a : int) => dt_seen(75, a)
    rule("n76", "n75") <| $(a : int) => dt_seen(76, a)
    rule("n77", "n76") <| $(a : int) => dt_seen(77, a)
    rule("n78", "n77") <| $(a : int) => dt_seen(78, a)
    rule("n79", "n78") <| $(a : int) => dt_seen(79, a)
    rule("n80", "n79") <| $(a : int) => dt_seen(80, a)
    rule("n81", "n80") <| $(a : int) => dt_seen(81, a)
    rule("n82", "n81") <| $(a : int) => dt_seen(82, a)
    rule("n83", "n82") <| $(a : int) => dt_seen(83, a)
    rule("n84", "n83") <| $(a : int) => dt_seen(84, a)
    rule("n85", "n84") <| $(a : int) => dt_seen(85, a)
    rule("n86", "n85") <| $(a : int) => dt_seen(86, a)
    rule("n87", "n86") <| $(a : int) => dt_seen(87, a)
    rule("n88", "n87") <| $(a : int) => dt_seen(88, a)
    rule("n89", "n88") <| $(a : int) => dt_seen(89, a)
    rule("n90", "n89") <| $(a : int) => dt_seen(90, a)
    rule("n91", "n90") <| $(a : int) => dt_seen(91, a)
    rule("n92", "n91") <| $(a : int) => dt_seen(92, a)
    rule("n93", "n92") <| $(a : int) => dt_seen(93, a)
    rule("n94", "n93") <| $(a : int) => dt_seen(94, a)
    rule("n95", "n94") <| $(a : int) => dt_seen(95, a)
    rule("n96", "n95") <| $(a : int) => dt_seen(96, a)
    rule("n97", "n96") <| $(a : int) => dt_seen(97, a)
    rule("n98", "n97") <| $(a : int) => dt_seen(98, a)
    rule("n99", "n98") <| $(a : int) => dt_seen(99, a)
    rule("n100", "n99") <| $(a : int) => dt_seen(100, a)
    rule("n101", "n100") <| $(a : int) => dt_seen(101, a)
    rule("n102", "n101") <| $(a : int) => dt_seen(102, a)
    rule("n103", "n102") <| $(a : int) => dt_seen(103, a)
    rule("n104", "n103") <| $(a : int) => dt_seen(104, a)
    rule("n105", "n104") <| $(a : int) => dt_seen(105, a)
    rule("n106", "n105") <| $(a : int) => dt_seen(106, a)
    rule("n107", "n106") <| $(a : int) => dt_seen(107, a)
    rule("n108", "n107") <| $(a : int) => dt_seen(108, a)
    rule("n109", "n108") <| $(a : int) => dt_seen(109, a)
    rule("n110", "n109") <| $(a : int) => dt_seen(110, a)
    rule("n111", "n110") <| $(a : int) => dt_seen(111, a)
    rule("n112", "n111") <| $(a : int) => dt_seen(112, a)
    rule("n113", "n112") <| $(a : int) => dt_seen(113, a)
    rule("n114", "n113") <| $(a : int) => dt_seen(114, a)
    rule("n115", "n114") <| $(a : int) => dt_seen(115, a)
    rule("n116", "n115") <| $(a : int) => dt_seen(116, a)
    rule("n117", "n116") <| $(a : int) => dt_seen(117, a)
    rule("n118", "n117") <| $(a : int) => dt_seen(118, a)
    rule("n119", "n118") <| $(a : int) => dt_seen(119, a)
    rule("n120", "n119") <| $(a : int) => dt_seen(120, a)
    rule("n121", "n120") <| $(a : int) => dt_seen(121, a)
    rule("n122", "n121") <| $(a : int) => dt_seen(122, a)
    rule("n123", "n122") <| $(a : int) => dt_seen(123, a)
    rule("n124", "n123") <| $(a : int) => dt_seen(124, a)
    rule("n125", "n124") <| $(a : int) => dt_seen(125, a)
    rule("n126", "n125") <| $(a : int) => dt_seen(126, a)
    rule("n127", "n126") <| $(a : int) => dt_seen(127, a)
    rule("n128", "n127") <| $(a : int) => dt_seen(128, a)
    rule("n129", "n128") <| $(a : int) => dt_seen(129, a)
    rule("n130", "n129") <| $(a : int) => dt_seen(130, a)
    rule("n131", "n130") <| $(a : int) => dt_seen(131, a)
    rule("n132", "n131") <| $(a : int) => dt_seen(132, a)
    rule("n133", "n132") <| $(a : int) => dt_seen(133, a)
    rule("n134", "n133") <| $(a : int) => dt_seen(134, a)
    rule("n135", "n134") <| $(a : int) => dt_seen(135, a)
    rule("n136", "n135") <| $(a : int) => dt_seen(136, a)
    rule("n137", "n136") <| $(a : int) => dt_seen(137, a)
    rule("n138", "n137") <| $(a : int) => dt_seen(138, a)
    rule("n139", "n138") <| $(a : int) => dt_seen(139, a)
    rule("n140", "n139") <| $(a : int) => dt_seen(140, a)
    rule("n141", "n140") <| $(a : int) => dt_seen(141, a)
    rule("n142", "n141") <| $(a : int) => dt_seen(142, a)
    rule("n143", "n142") <| $(a : int) => dt_seen(143, a)
    rule("n144", "n143") <| $(a : int) => dt_seen(144, a)
    rule("n145", "n144") <| $(a : int) => dt_seen(145, a)
    rule("n146", "n145") <| $(a : int) => dt_seen(146, a)
    rule("n147", "n146") <| $(a : int) => dt_seen(147, a)
    rule("n148", "n147") <| $(a : int) => dt_seen(148, a)
    rule("n149", "n148") <| $(a : int) => dt_seen(149, a)
    rule("n150", "n149") <| $(a : int) => dt_seen(150, a)
    rule("n151", "n150") <| $(a : int) => dt_seen(151, a)
    rule("n152", "n151") <| $(a : int) => dt_seen(152, a)
    rule("n153", "n152") <| $(a : int) => dt_seen(153, a)
    rule("n154", "n153") <| $(a : int) => dt_seen(154, a)
    rule("n155", "n154") <| $(a : int) => dt_seen(155, a)
    rule("n156", "n155") <| $(a : int) => dt_seen(156, a)
    rule("n157", "n156") <| $(a : int) => dt_seen(157, a)
    rule("n158", "n157") <| $(a : int) => dt_seen(158, a)
    rule("n159", "n158") <| $(a : int) => dt_seen(159, a)
    rule("n160", "n159") <| $(a : int) => dt_seen(160, a)
    rule("n161", "n160") <| $(a : int) => dt_seen(161, a)
    rule("n162", "n161") <| $(a : int) => dt_seen(162, a)
    rule("n163", "n162") <| $(a : int) => dt_seen(163, a)
    rule("n164", "n163") <| $(a : int) => dt_seen(164, a)
    rule("n165", "n164") <| $(a : int) => dt_seen(165, a)
    rule("n166", "n165") <| $(a : int) => dt_seen(166, a)
    rule("n167", "n166") <| $(a : int) => dt_seen(167, a)
    rule("n168", "n167") <| $(a : int) => dt_seen(168, a)
    rule("n169", "n168") <| $(a : int) => dt_seen(169, a)
    rule("n170", "n169") <| $(a : int) => dt_seen(170, a)
    rule("n171", "n170") <| $(a : int) => dt_seen(171, a)
    rule("n172", "n171") <| $(a : int) => dt_seen(172, a)
    rule("n173", "n172") <| $(a : int) => dt_seen(173, a)
    rule("n174", "n173") <| $(a : int) => dt_seen(174, a)
    rule("n175", "n174") <| $(a : int) => dt_seen(175, a)
    rule("n176", "n175") <| $(a : int) => dt_seen(176, a)
    rule("n177", "n176") <| $(a : int) => dt_seen(177, a)
    rule("n178", "n177") <| $(a : int) => dt_seen(178, a)
    rule("n179", "n178") <| $(a : int) => dt_seen(179, a)
    rule("n180", "n179") <| $(a : int) => dt_seen(180, a)
    rule("n181", "n180") <| $(a : int) => dt_seen(181, a)
    rule("n182", "n181") <| $(a : int) => dt_seen(182, a)
    rule("n183", "n182") <| $(a : int) => dt_seen(183, a)
    rule("n184", "n183") <| $(a : int) => dt_seen(184, a)
    rule("n185", "n184") <| $(a : int) => dt_seen(185, a)
    rule("n186", "n185") <| $(a : int) => dt_seen(186, a)
    rule("n187", "n186") <| $(a : int) => dt_seen(187, a)
    rule("n188", "n187") <| $(a : int) => dt_seen(188, a)
    rule("n189", "n188") <| $(a : int) => dt_seen(189, a)
    rule("n190", "n189") <| $(a : int) => dt_seen(190, a)
    rule("n191", "n190") <| $(a : int) => dt_seen(191, a)
    rule("n192", "n191") <| $(a : int) => dt_seen(192, a)
    rule("n193", "n192") <| $(a : int) => dt_seen(193, a)
    rule("n194", "n193") <| $(a : int) => dt_seen(194, a)
    rule("n195", "n194") <| $(a : int) => dt_seen(195, a)
    rule("n196", "n195") <| $(a : int) => dt_seen(196, a)
    rule("n197", "n196") <| $(a : int) => dt_seen(197, a)
    rule("n198", "n197") <| $(a : int) => dt_seen(198, a)
    rule("n199", "n198") <| $(a : int) => dt_seen(199, a)
    rule("n200", "n199") <| $(a : int) => dt_seen(200, a)
    rule("n201", "n200") <| $(a : int) => dt_seen(201, a)
    rule("n202", "n201") <| $(a : int) => dt_seen(202, a)
    rule("n203", "n202") <| $(a : int) => dt_seen(203, a)
    rule("n204", "n203") <| $(a : int) => dt_seen(204, a)
    rule("n205", "n204") <| $(a : int) => dt_seen(205, a)
    rule("n206", "n205") <| $(a : int) => dt_seen(206, a)
    rule("n207", "n206") <| $(a : int) => dt_seen(207, a)
    rule("n208", "n207") <| $(a : int) => dt_seen(208, a)
    rule("n209", "n208") <| $(a : int) => dt_seen(209, a)
    rule("n210", "n209") <| $(a : int) => dt_seen(210, a)
    rule("n211", "n210") <| $(a : int) => dt_seen(211, a)
    rule("n212", "n211") <| $(a : int) => dt_seen(212, a)
    rule("n213", "n212") <| $(a : int) => dt_seen(213, a)
    rule("n214", "n213") <| $(a : int) => dt_seen(214, a)
    rule("n215", "n214") <| $(a : int) => dt_seen(215, a)
    rule("n216", "n215") <| $(a : int) => dt_seen(216, a)
    rule("n217", "n216") <| $(a : int) => dt_seen(217, a)
    rule("n218", "n217") <| $(a : int) => dt_seen(218, a)
    rule("n219", "n218") <| $(a : int) => dt_seen(219, a)
    rule("n220", "n219") <| $(a : int) => dt_seen(220, a)
    rule("n221", "n220") <| $(a : int) => dt_seen(221, a)
    rule("n222", "n221") <| $(a : int) => dt_seen(222, a)
    rule("n223", "n222") <| $(a : int) => dt_seen(223, a)
    rule("n224", "n223") <| $(a : int) => dt_seen(224, a)
    rule("n225", "n224") <| $(a : int) => dt_seen(225, a)
    rule("n226", "n225") <| $(a : int) => dt_seen(226, a)
    rule("n227", "n226") <| $(a : int) => dt_seen(227, a)
    rule("n228", "n227") <| $(a : int) => dt_seen(228, a)
    rule("n229", "n228") <| $(a : int) => dt_seen(229, a)
    rule("n230", "n229") <| $(a : int) => dt_seen(230, a)
    rule("n231", "n230") <| $(a : int) => dt_seen(231, a)
    rule("n232", "n231") <| $(a : int) => dt_seen(232, a)
    rule("n233", "n232") <| $(a : int) => dt_seen(233, a)
    rule("n234", "n233") <| $(a : int) => dt_seen(234, a)
    rule("n235", "n234") <| $(a : int) => dt_seen(235, a)
    rule("n236", "n235") <| $(a : int) => dt_seen(236, a)
    rule("n237", "n236") <| $(a : int) => dt_seen(237, a)
    rule("n238", "n237") <| $(a : int) => dt_seen(238, a)
    rule("n239", "n238") <| $(a : int) => dt_seen(239, a)
    rule("n240", "n239") <| $(a : int) => dt_seen(240, a)
    rule("n241", "n240") <| $(a : int) => dt_seen(241, a)
    rule("n242", "n241") <| $(a : int) => dt_seen(242, a)
    rule("n243", "n242") <| $(a : int) => dt_seen(243, a)
    rule("n244", "n243") <| $(a : int) => dt_seen(244, a)
    rule("n245", "n244") <| $(a : int) => dt_seen(245, a)
    rule("n246", "n245") <| $(a : int) => dt_seen(246, a)
    rule("n247", "n246") <| $(a : int) => dt_seen(247, a)
    rule("n248", "n247") <| $(a : int) => dt_seen(248, a)
    rule("n249", "n248") <| $(a : int) => dt_seen(249, a)
    rule("n250", "n249") <| $(a : int) => dt_seen(250, a)
    rule("n251", "n250") <| $(a : int) => dt_seen(251, a)
    rule("n252", "n251") <| $(a : int) => dt_seen(252, a)
    rule("n253", "n252") <| $(a : int) => dt_seen(253, a)
    rule("n254", "n253") <| $(a : int) => dt_seen(254, a)
    rule("n255", "n254") <| $(a : int) => dt_seen(255, a)
    rule("n256", "n255") <| $(a : int) => dt_seen(256, a)
    rule("n257", "n256") <| $(a : int) => dt_seen(257, a)
    rule("n258", "n257") <| $(a : int) => dt_seen(258, a)
    rule("n259", "n258") <| $(a : int) => dt_seen(259, a)
    rule("n260", "n259") <| $(a : int) => dt_seen(260, a)
    rule("n261", "n260") <| $(a : int) => dt_seen(261, a)
    rule("n262", "n261") <| $(a : int) => dt_seen(262, a)
    rule("n263", "n262") <| $(a : int) => dt_seen(263, a)
    rule("n264", "n263") <| $(a : int) => dt_seen(264, a)
    rule("n265", "n264") <| $(a : int) => dt_seen(265, a)
    rule("n266", "n265") <| $(a : int) => dt_seen(266, a)
    rule("n267", "n266") <| $(a : int) => dt_seen(267, a)
    rule("n268", "n267") <| $(a : int) => dt_seen(268, a)
    rule("n269", "n268") <| $(a : int) => dt_seen(269, a)
    rule("n270", "n269") <| $(a : int) => dt_seen(270, a)
    rule("n271", "n270") <| $(a : int) => dt_seen(271, a)
    rule("n272", "n271") <| $(a : int) => dt_seen(272, a)
    rule("n273", "n272") <| $(a : int) => dt_seen(273, a)
    rule("n274", "n273") <| $(a : int) => dt_seen(274, a)
    rule("n275", "n274") <| $(a : int) => dt_seen(275, a)
    rule("n276", "n275") <| $(a : int) => dt_seen(276, a)
    rule("n277", "n276") <| $(a : int) => dt_seen(277, a)
    rule("n278", "n277") <| $(a : int) => dt_seen(278, a)
    rule("n279", "n278") <| $(a : int) => dt_seen(279, a)
    rule("n280", "n279") <| $(a : int) => dt_seen(280, a)
    rule("n281", "n280") <| $(a : int) => dt_seen(281, a)
    rule("n282", "n281") <| $(a : int) => dt_seen(282, a)
    rule("n283", "n282") <| $(a : int) => dt_seen(283, a)
    rule("n284", "n283") <| $(a : int) => dt_seen(284, a)
    rule("n285", "n284") <| $(a : int) => dt_seen(285, a)
    rule("n286", "n285") <| $(a : int) => dt_seen(286, a)
    rule("n287", "n286") <| $(a : int) => dt_seen(287, a)
    rule("n288", "n287") <| $(a : int) => dt_seen(288, a)
    rule("n289", "n288") <| $(a : int) => dt_seen(289, a)
    rule("n290", "n289") <| $(a : int) => dt_seen(290, a)
    rule("n291", "n290") <| $(a : int) => dt_seen(291, a)
    rule("n292", "n291") <| $(a : int) => dt_seen(292, a)
    rule("n293", "n292") <| $(a : int) => dt_seen(293, a)
    rule("n294", "n293") <| $(a : int) => dt_seen(294, a)
    rule("n295", "n294") <| $(a : int) => dt_seen(295, a)
    rule("n296", "n295") <| $(a : int) => dt_seen(296, a)
    rule("n297", "n296") <| $(a : int) => dt_seen(297, a)
    rule("n298", "n297") <| $(a : int) => dt_seen(298, a)
    rule("n299", "n298") <| $(a : int) => dt_seen(299, a)
    root("n299")
}

[test(description = "the reduce table reaches every production's work: a grammar of 300 productions reduces one NUM by each in order, and each action logs its own production")]
def test_dispatch_every_production(t : T?) {
    dt_log |> clear()
    var p : Parser
    parser_open(p, "7", "calc.txt")
    t |> equal(dt_chain(p), 7)
    t |> success(!p.failed, p.err)
    t |> equal(length(dt_log), 300)
    var order = true
    for (k, seen in count(), dt_log) {
        order = order && seen == k
    }
    t |> success(order, "{dt_log}")
}

var private gd_log : array<int>
var private gd_state = -1
var private gd_term = -1

//! production `k`'s action of the `gd_*` grammars: logs `k`, passes the value on
def gd_seen(k, v : int) : int {
    gd_log |> push(k)
    return v
}

//! the on_error hook of the `gd_*` grammars: the refused terminal and the top state now, the
//! default message
[unused_argument(p, expected)]
def gd_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    gd_state = r.states[length(r.states) - 1]
    gd_term = r.term
    return BisonAnswer()
}

// every rule carries an action that logs its production: a non-associative `<` (cells `no_default`
// holds), a left `+`, an empty rule, a unit rule
[bison(tokens = CTok, lexer = calc_lex, on_error = gd_hook, state_items = "gd_items")]
def gd_most(var p : Parser) : int {
    prec_nonassoc("<")
    prec_left("+")
    rule("top", "e") <| $(a : int) => gd_seen(0, a)
    rule("e", "e '<' e") <| $(a, b : int) => gd_seen(1, a < b ? 1 : 0)
    rule("e", "e '+' e") <| $(a, b : int) => gd_seen(2, a + b)
    rule("e", "'(' e ')'") <| $(a : int) => gd_seen(3, a)
    rule("e", "t") <| $(a : int) => gd_seen(4, a)
    rule("e", "'/' opt '/'") <| $(a : int) => gd_seen(5, a)
    rule("t", "NUM") <| $(n : FlexToken) => gd_seen(6, to_int(text(p.lexer, n)))
    rule("t", "'-' t") <| $(a : int) => gd_seen(7, -a)
    rule("opt", "") <| $() => gd_seen(8, 0)
    rule("opt", "NUM") <| $(n : FlexToken) => gd_seen(9, to_int(text(p.lexer, n)))
    root("top")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = gd_hook, default_reduction = "consistent")]
def gd_consistent(var p : Parser) : int {
    prec_nonassoc("<")
    prec_left("+")
    rule("top", "e") <| $(a : int) => gd_seen(0, a)
    rule("e", "e '<' e") <| $(a, b : int) => gd_seen(1, a < b ? 1 : 0)
    rule("e", "e '+' e") <| $(a, b : int) => gd_seen(2, a + b)
    rule("e", "'(' e ')'") <| $(a : int) => gd_seen(3, a)
    rule("e", "t") <| $(a : int) => gd_seen(4, a)
    rule("e", "'/' opt '/'") <| $(a : int) => gd_seen(5, a)
    rule("t", "NUM") <| $(n : FlexToken) => gd_seen(6, to_int(text(p.lexer, n)))
    rule("t", "'-' t") <| $(a : int) => gd_seen(7, -a)
    rule("opt", "") <| $() => gd_seen(8, 0)
    rule("opt", "NUM") <| $(n : FlexToken) => gd_seen(9, to_int(text(p.lexer, n)))
    root("top")
}

[bison(tokens = CTok, lexer = calc_lex, on_error = gd_hook, default_reduction = "accepting")]
def gd_accepting(var p : Parser) : int {
    prec_nonassoc("<")
    prec_left("+")
    rule("top", "e") <| $(a : int) => gd_seen(0, a)
    rule("e", "e '<' e") <| $(a, b : int) => gd_seen(1, a < b ? 1 : 0)
    rule("e", "e '+' e") <| $(a, b : int) => gd_seen(2, a + b)
    rule("e", "'(' e ')'") <| $(a : int) => gd_seen(3, a)
    rule("e", "t") <| $(a : int) => gd_seen(4, a)
    rule("e", "'/' opt '/'") <| $(a : int) => gd_seen(5, a)
    rule("t", "NUM") <| $(n : FlexToken) => gd_seen(6, to_int(text(p.lexer, n)))
    rule("t", "'-' t") <| $(a : int) => gd_seen(7, -a)
    rule("opt", "") <| $() => gd_seen(8, 0)
    rule("opt", "NUM") <| $(n : FlexToken) => gd_seen(9, to_int(text(p.lexer, n)))
    root("top")
}

//! the `gd_*` grammar as text rules, for `lr_parse` over the same tables
def private gd_grammar() : TextGrammar {
    let rules <- [TextRule(lhs = "top", rhs = "e"), TextRule(lhs = "e", rhs = "e '<' e"),
                  TextRule(lhs = "e", rhs = "e '+' e"), TextRule(lhs = "e", rhs = "'(' e ')'"),
                  TextRule(lhs = "e", rhs = "t"), TextRule(lhs = "e", rhs = "'/' opt '/'"),
                  TextRule(lhs = "t", rhs = "NUM"), TextRule(lhs = "t", rhs = "'-' t"),
                  TextRule(lhs = "opt", rhs = ""), TextRule(lhs = "opt", rhs = "NUM")]
    let precs <- [TextPrec(assoc = PrecAssoc.nonassoc, names <- ["<"]),
                  TextPrec(assoc = PrecAssoc.left, names <- ["+"])]
    return <- grammar_from_text(rules, precs, "top", { "NUM" => 256 })
}

// a unit ladder with no action on its unit rules and a logging action on every other
[bison(tokens = CTok, lexer = calc_lex, on_error = gd_hook)]
def gd_units(var p : Parser) : int {
    rule("top", "e") <| $(a : int) => gd_seen(0, a)
    rule("e", "e '+' t") <| $(a, b : int) => gd_seen(1, a + b)
    rule("e", "t")
    rule("t", "t '*' u") <| $(a, b : int) => gd_seen(3, a * b)
    rule("t", "u")
    rule("u", "'(' e ')'") <| $(a : int) => gd_seen(5, a)
    rule("u", "NUM") <| $(n : FlexToken) => gd_seen(6, to_int(text(p.lexer, n)))
    rule("u", "'-' u") <| $(a : int) => gd_seen(7, -a)
    root("top")
}

// the unit ladder with a postfix '^' on `u`: a state that reduces `t: u` also shifts '^', so it reads the next
// token, and `e: t` then runs with that token held - the reduces a held-token unit chain runs
[bison(tokens = CTok, lexer = calc_lex, on_error = gd_hook, counted = "gd_chain_counted")]
def gd_chain(var p : Parser) : int {
    rule("top", "e") <| $(a : int) => gd_seen(0, a)
    rule("e", "e '+' t") <| $(a, b : int) => gd_seen(1, a + b)
    rule("e", "t")
    rule("t", "t '*' u") <| $(a, b : int) => gd_seen(3, a * b)
    rule("t", "u")
    rule("u", "'(' e ')'") <| $(a : int) => gd_seen(5, a)
    rule("u", "NUM") <| $(n : FlexToken) => gd_seen(6, to_int(text(p.lexer, n)))
    rule("u", "u '^'") <| $(a : int) => gd_seen(7, a * a)
    root("top")
}

//! the `gd_units` grammar as text rules, with `u: u '^'` in place of `u: '-' u` when `postfix`
def private gd_units_grammar(postfix : bool = false) : TextGrammar {
    let rules <- [TextRule(lhs = "top", rhs = "e"), TextRule(lhs = "e", rhs = "e '+' t"),
                  TextRule(lhs = "e", rhs = "t"), TextRule(lhs = "t", rhs = "t '*' u"),
                  TextRule(lhs = "t", rhs = "u"),
                  TextRule(lhs = "u", rhs = "'(' e ')'"), TextRule(lhs = "u", rhs = "NUM"),
                  TextRule(lhs = "u", rhs = postfix ? "u '^'" : "'-' u")]
    let precs : array<TextPrec>
    return <- grammar_from_text(rules, precs, "top", { "NUM" => 256 })
}

//! the terminals `calc_lex` reads from `src` through the kinds of `g`, -2 for a kind it does not know
def private gd_terms(g : TextGrammar; src : string) : array<int> {
    var p : Parser
    parser_open(p, src, "calc.txt")
    var out : array<int>
    while (calc_lex(p.lexer)) {
        let k = p.lexer.tok.kind
        out |> push(k >= 0 ? find_index(g.term_kinds, k) : -1)
    }
    for (x in out) {
        x = x < 0 ? -2 : x
    }
    return <- out
}

//! the driver's observable run of `parse` over `src` - the logged productions, accept or the
//! refused terminal and top state - against `lr_parse` over `t`, keeping the reductions `logged` marks
def private gd_compare(parse : function<(var p : Parser) : int>; g : TextGrammar; t : LalrTables;
                       logged : array<bool>; src : string) : tuple<driver : string; tables : string> {
    gd_log |> clear()
    gd_state = -1
    gd_term = -1
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let driver = p.failed ? "{gd_log} refused {gd_term} in {gd_state}" : "{gd_log} accepted {v}"
    let res <- lr_parse(t, gd_terms(g, src))
    let prods <- [for (r in res.reductions); r - 1; where logged[r - 1]]
    let tables = res.ok ? "{prods} accepted {v}" : "{prods} refused {res.token} in {res.state}"
    return (driver = driver, tables = tables)
}

//! the inputs the `gd_*` grammars run against `lr_parse`
def private gd_inputs() : array<string> => <- ["1", "1 + 2", "(1 + 2) + 3", "1 < 2", "1 < 2 < 3",
    "1 + 2 < 3 + 4", "- - 1", "/ /", "/ 5 /", "/ 5", "1 +", "", ")", "1 2", "1 * 2", "1 @", "# 1",
    "1 + #", "(1", "1 )", "1 < 2 )", "((1))", "/ / + 1", "- / /", "1 < (2 < 3)", "* 1", "(1 < 2) < 3"]

[test(description = "the generated driver's loop head and lr_parse's lr_action / lr_no_read_action are one rule: over the same tables the driver reduces by the same productions in the same order and accepts, or refuses the same terminal in the same state, as lr_parse - default reductions under most, consistent and accepting, an empty cell of a state with a default, a nonassoc cell, unknown, negative and out-of-range token kinds, the end of input, a unit ladder whose unit rules have no action")]
def test_driver_matches_lr_parse(t : T?) {
    let g <- gd_grammar()
    t |> equal(g.err, "")
    let every <- [for (_ in range(10)); true]
    let modes <- [DefaultReduction.most, DefaultReduction.consistent, DefaultReduction.accepting]
    let parsers <- [@@gd_most, @@gd_consistent, @@gd_accepting]
    for (mode, parse in modes, parsers) {
        let res <- resolve_precedence(build_lalr(g.builder, g.root, mode), g.builder)
        if (mode == DefaultReduction.most) {
            var inscope items <- [for (s in range(res.tables.nstates)); [for (it in state_items(res.tables, s)); describe_item(res.tables, it)]]
            t |> equal(items, gd_items)
        }
        for (src in gd_inputs()) {
            let got = gd_compare(parse, g, res.tables, every, src)
            t |> equal(got.driver, got.tables, "{mode} '{src}'")
        }
    }
    let u <- gd_units_grammar()
    t |> equal(u.err, "")
    let ures <- resolve_precedence(build_lalr(u.builder, u.root), u.builder)
    let acts <- [true, true, false, true, false, true, true, true]
    for (src in gd_inputs()) {
        let got = gd_compare(@@gd_units, u, ures.tables, acts, src)
        t |> equal(got.driver, got.tables, "units '{src}'")
    }
    let c <- gd_units_grammar(true)
    t |> equal(c.err, "")
    let cres <- resolve_precedence(build_lalr(c.builder, c.root), c.builder)
    var inscope chain_inputs <- gd_inputs()
    chain_inputs |> push_from <| ["1 ^ + 2", "(1 ^) ^", "1 + 2 ^ * 3", "(1)", "1 + 2 ^ ^", "1 ^ 2"]
    for (src in chain_inputs) {
        let got = gd_compare(@@gd_chain, c, cres.tables, acts, src)
        t |> equal(got.driver, got.tables, "chain '{src}'")
    }
}

// `gd_chain` under accepting: no state has a default, so the unit a state takes is found among its cells
[bison(tokens = CTok, lexer = calc_lex, default_reduction = "accepting", counted = "gd_chain_cells")]
def gd_chain_accepting(var p : Parser) : int {
    rule("top", "e") <| $(a : int) => a
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' u") <| $(a, b : int) => a * b
    rule("t", "u")
    rule("u", "'(' e ')'") <| $(a : int) => a
    rule("u", "NUM") <| $(n : FlexToken) => to_int(text(p.lexer, n))
    rule("u", "u '^'") <| $(a : int) => a * a
    root("top")
}

//! the reclassify hook of `uc_retag`: 'z' is taken as 'q'
def uc_retag_kind(p : Parser) : int => p.lexer.tok.kind == 'z' ? 'q' : p.lexer.tok.kind

// `u: p` is a free unit reduced with a token held right after `p`'s action, past which the hook turns 'z' into
// 'q': a changed kind counts as a read, so the state of `p` belongs to the stack 'q' is refused on
[bison(tokens = CTok, lexer = letter_lex, reclassify = uc_retag_kind, counted = "uc_retag_counted")]
def uc_retag(var p : Parser) : string {
    rule("s", "u 'k'") <| $(u : string) => "{u}k"
    rule("s", "p 'y'") <| $(x : string) => "{x}y"
    rule("s", "'q'") <| $() => "q"
    rule("u", "p")
    rule("u", "'w'") <| $() => "w"
    rule("p", "'a'") <| $() => "a"
    rule("p", "'a' 'b'") <| $() => "ab"
    root("s")
}

var private ub_log : array<string>

//! the refusal record of `ub_cycle`, logged
[unused_argument(p)]
def ub_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let ex <- invoke(expected)
    ub_log |> push("bound={r.bound} read={r.read_states} now={r.states} expected={ex}")
    return BisonAnswer()
}

// a cycle of free units in states that read: A ::= B ::= A, with B also before 'z' - a held-token chain
// that only the reduce bound ends
[bison(tokens = CTok, lexer = letter_lex, on_error = ub_hook, expected = 1, expected_rr = 1)]
def ub_cycle(var p : Parser) : int {
    rule("A", "B") <| $(b : int) => b
    rule("S", "B 'z'") <| $(b : int) => b
    rule("S", "B") <| $(b : int) => b
    rule("B", "A")
    rule("B", "'x'") <| $() => 1
    root("S")
}

// A ::= B ::= A in defaulted states: the reduce bound stops it with no token held, so the driver reads there
[bison(tokens = CTok, lexer = letter_lex, on_error = ub_hook, counted = "ub_loop_counted")]
def ub_loop(var p : Parser) : int {
    rule("A", "B") <| $(b : int) => b
    rule("S", "B") <| $(b : int) => b
    rule("B", "A")
    rule("B", "'x'") <| $() => 1
    root("S")
}

[test(description = "a free unit's reduce the new top takes on the held token after a reduce runs in that reduce's step, not as a loop turn: on the postfix ladder gd_chain the turns fall short of shifts + reductions + accepts + refusals by exactly the held e: t reduces - 1 on '1 + 2', 2 on '(1)', 1 on the refused '1 2' - while every reduction, free unit, goto and state write is still counted, and the value is the one the turns gave")]
def test_unit_chain_in_reduce_step(t : T?) {
    for (row in [(src = "1 + 2", chained = 1l, value = 3, frees = 3l), (src = "(1)", chained = 2l, value = 1, frees = 4l),
                 (src = "1 2", chained = 1l, value = 0, frees = 2l)]) {
        var p : Parser
        parser_open(p, row.src, "calc.txt")
        var ctx <- make_gd_chain_counted_stacks(0)
        let v = gd_chain_counted_with(p, ctx)
        t |> equal(v, row.value, row.src)
        let k = ctx.counts
        let turns = k[int(BisonCount.turns)]
        let made = k[int(BisonCount.shifts)] + k[int(BisonCount.reductions)] + k[int(BisonCount.accepts)] + k[int(BisonCount.refusals)]
        t |> equal(made - turns, row.chained, "chained reduces '{row.src}'")
        t |> equal(k[int(BisonCount.free_units)], row.frees, "free units '{row.src}'")
        t |> equal(k[int(BisonCount.goto_reads)], k[int(BisonCount.reductions)], "a goto per reduce '{row.src}'")
    }
}

[test(description = "a state with no default reduction chains the free unit one of its cells takes: under accepting the postfix ladder chains t: u and e: t on the held token - 3 chained reduces on '1 + 2', 4 on '(1)' - the value the turns give")]
def test_unit_chain_from_cells(t : T?) {
    for (row in [(src = "1 + 2", chained = 3l, value = 3), (src = "(1)", chained = 4l, value = 1)]) {
        var p : Parser
        parser_open(p, row.src, "calc.txt")
        var ctx <- make_gd_chain_cells_stacks(0)
        t |> equal(gd_chain_cells_with(p, ctx), row.value, row.src)
        let k = ctx.counts
        let made = k[int(BisonCount.shifts)] + k[int(BisonCount.reductions)] + k[int(BisonCount.accepts)] + k[int(BisonCount.refusals)]
        t |> equal(made - k[int(BisonCount.turns)], row.chained, "chained reduces '{row.src}'")
    }
}

[test(description = "a reclassify hook's changed kind counts as a read, so a free unit reduced after it keeps the state it removes, as a loop turn does: 'a z', 'z' taken as 'q' after p: 'a', is refused with the expected set of the stack 'q' was read on - 'k' and 'y' - with 2 kept states; 'a k' and 'a y' parse")]
def test_unit_chain_after_retag(t : T?) {
    for (row in [(src = "a z", res = "1:3: unexpected 'q', expected one of: 'k', 'y'"), (src = "a k", res = "ak"), (src = "a y", res = "ay")]) {
        var p : Parser
        parser_open(p, row.src)
        let v = uc_retag(p)
        t |> equal(p.failed ? p.err : v, row.res, row.src)
    }
    var p : Parser
    parser_open(p, "a z")
    var ctx <- make_uc_retag_counted_stacks(0)
    uc_retag_counted_with(p, ctx)
    t |> equal(ctx.counts[int(BisonCount.saved_writes)], 2l, "kept states")
}

[test(description = "the reduce bound ends a held-token chain that cycles: A ::= B ::= A on 'x' is refused at the bound with the end of input, its record the bound's - read [0, 2], now [0, 3], expected 'z'", timeout = 120)]
def test_unit_chain_bound(t : T?) {
    ub_log |> clear()
    var p : Parser
    parser_open(p, "x", "f")
    ub_cycle(p)
    t |> equal(p.err, "f:1:2: unexpected end of input, expected one of: 'z'")
    t |> equal(ub_log, ["bound=true read=[ 0, 2] now=[ 0, 3] expected=[ 0]"])
}

[test(description = "at the reduce bound with no token held the driver reads a token and takes its cell in the same loop turn: A ::= B ::= A on 'x' takes 1,000,002 turns - 2 shifts and reads, 1,000,000 reductions - and refuses the end of input at the bound", timeout = 120)]
def test_bound_read_one_turn(t : T?) {
    ub_log |> clear()
    var p : Parser
    parser_open(p, "x", "f")
    var ctx <- make_ub_loop_counted_stacks(0)
    ub_loop_counted_with(p, ctx)
    t |> success(p.failed, "refused at the bound")
    t |> equal(ctx.counts[int(BisonCount.turns)], 1000002l)
    t |> equal(ctx.counts[int(BisonCount.reductions)], 1000000l)
    t |> equal(ctx.counts[int(BisonCount.refusals)], 1l)
}

[test(description = "a parse that resumes on the token an end_before parse left pending reads that token's cell: '1 + 2 3 * 4' gives (1+2) with 3 pending, then (3*4) from the start state, which takes it")]
def test_resume_reads_cell(t : T?) {
    var p : Parser
    parser_open(p, "1 + 2 3 * 4", "calc.txt")
    t |> equal(eb_counted(p), "(1+2)")
    t |> success(p.pending && !p.failed, "the second number pending")
    t |> equal(eb_counted(p), "(3*4)")
    t |> success(!p.failed, p.err)
}

[test(description = "on_error: at a refusal of the reduce bound the record's takes_end is false without a walk - the cycle A ::= B ::= A refuses the end of input at the bound, the hook is handed bound and not takes_end")]
def test_takes_end_at_bound(t : T?) {
    oe_mode = "loop"
    oe_calls = 0
    oe_bound = false
    oe_takes_end = true
    var p : Parser
    parser_open(p, "x")
    t |> equal(oe_loop(p), 0)
    t |> equal(oe_calls, 1)
    t |> success(oe_bound, "the bound refused the token")
    t |> success(!oe_takes_end, "takes_end is false at the bound")
}

[test(description = "the rules of a unit class share one value stack: the parse context of the action-less ladder holds four value stacks fewer than the same ladder with a pass-on action on every unit rule")]
def test_unit_class_one_stack(t : T?) {
    let free = typeinfo sizeof(make_uc_free_stacks(0))
    let moved = typeinfo sizeof(make_uc_moved_stacks(0))
    t |> equal(moved - free, 4 * typeinfo sizeof(type<array<int>>))
}

//! a module of two `[bison]` grammars over `Tok`: `uf`, a ladder with the action-less unit rule
//! `e: t` (table production 3), and `ch`, a chain of `n` productions each the unit production of the
//! one before with an action
def private dispatch_module(n : int) : string {
    let chain = join([for (k in range(1, n)); "    rule(\"n{k}\", \"n{k - 1}\") <| $(a : int) => a\n"], "")
    return ("options gen2\noptions remove_unused_symbols = false\nrequire strings\nrequire flex/flex_macro\nrequire bison/bison_macro\n{TOK_ENUM}"
        + "[flex]\ndef lx(var lx : FlexLexer) : bool \{\n    rule(\"[0-9]+\") \{\n        lx |> emit(256)\n    \}\n"
        + "    rule(\"[+()]\") \{\n        lx |> emit(first_character(text(lx)))\n    \}\n\}\n"
        + "[bison(tokens = Tok, lexer = lx)]\ndef uf(var p : Parser) : int \{\n"
        + "    rule(\"top\", \"e\") <| $(a : int) => a\n    rule(\"e\", \"e '+' t\") <| $(a, b : int) => a + b\n"
        + "    rule(\"e\", \"t\")\n    rule(\"t\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    rule(\"t\", \"'(' e ')'\") <| $(a : int) => a\n\}\n"
        + "[bison(tokens = Tok, lexer = lx)]\ndef ch(var p : Parser) : int \{\n"
        + "    rule(\"n0\", \"NUM\") <| $(n : FlexToken) => 0\n{chain}    root(\"n{n - 1}\")\n\}\n")
}

//! the text of the function `func` of `dispatch_module(n)`, "" when the module declares none
def private walk_driver(n : int; func : string) : tuple<text : string; issues : string> {
    var text = ""
    let issues = compiled_body("dispatch.das", dispatch_module(n), func) $(body) {
        text = describe(body)
    }
    return (text = text, issues = issues)
}

[test(description = "a reduce reaches its production's work in one read: in the driver of a chain of 300 productions the production number is only declared and used as an index - no comparison on it - and the reduce table is read at it once")]
def test_reduce_reads_its_production(t : T?) {
    let got = walk_driver(300, "ch`bison`drive")
    t |> equal(got.issues, "")
    let named = count(got.text, "bison`prod")
    let declared = count(got.text, "let bison`prod")
    let indexed = count(got.text, "[bison`prod]")
    t |> success(named > 0, "the driver names the production")
    t |> equal(named, declared + indexed, got.text)
    t |> equal(count(got.text, "bison`tab`reduce[bison`prod]"), 1)
}

//! the global variables named inside the `while` loops of the expressions it visits, the tables
//! (`bison`tab`<col>`) named there other than as the function's arguments, and the locals anywhere whose
//! initializer names a table argument or a global while the local is a reference, an array, a table or a
//! pointer - an alias or a copy a read could go through instead of the argument
class private LoopGlobals : AstVisitor {
    loops : int
    seen : int
    names : array<string>
    tables : array<string>
    holders : array<string>
    aliases : array<string>
    def override preVisitExprLetVariableInit(expr : ExprLet?; arg : VariablePtr; init : ExpressionPtr) : void {
        let t = arg._type
        let holds = t.flags.ref || t.baseType == Type.tArray || t.baseType == Type.tTable || t.baseType == Type.tPointer
        holders |> push(holds ? string(arg.name) : "")
    }
    def override visitExprLetVariableInit(expr : ExprLet?; arg : VariablePtr; var init : ExpressionPtr) : ExpressionPtr {
        holders |> pop()
        return init
    }
    def override preVisitExprWhile(expr : ExprWhile?) : void {
        loops++
        seen++
    }
    def override visitExprWhile(var expr : ExprWhile?) : ExpressionPtr {
        loops--
        return expr
    }
    def override preVisitExprVar(expr : ExprVar?) : void {
        let name = string(expr.name)
        let global = !expr.varFlags.local && !expr.varFlags.argument && !expr.varFlags._block
        if (!empty(holders) && !empty(back(holders)) && (global || (expr.varFlags.argument && starts_with(name, "bison`tab`")))) {
            aliases |> push("{back(holders)} <- {name}")
        }
        return if (loops == 0)
        if (global) {
            names |> push(name)
        }
        if (starts_with(name, "bison`tab`") && !expr.varFlags.argument) {
            tables |> push(name)
        }
    }
}

//! the globals the loops of the compiled function `func` of the module `text` name, the tables they
//! read other than as arguments, the locals that alias or copy a table and the number of loops; the
//! issues when it does not compile
def private loop_globals(text, func : string) : tuple<names : array<string>; tables : array<string>; aliases : array<string>; loops : int; issues : string> {
    var names, tables, aliases : array<string>
    var loops = 0
    let issues = compiled_body("loop_globals.das", text, func) $(body) {
        var walker = new LoopGlobals()
        make_visitor(*walker) $(adapter) {
            body |> visit(adapter)
        }
        names |> push_from(walker.names)
        tables |> push_from(walker.tables)
        aliases |> push_from(walker.aliases)
        loops = walker.seen
        unsafe {
            delete walker
        }
    }
    return (names <- names, tables <- tables, aliases <- aliases, loops = loops, issues = issues)
}

//! `dispatch_module`'s `uf` with every table read the driver can emit: a `%nonassoc` cell, a
//! `reclassify` hook, an `on_error` hook, `end_before` and a `counted` twin
let private LOOP_TABLES_HOOKS = ("def lg_kind(p : Parser) : int \{\n    return p.lexer.tok.kind\n\}\n"
    + "[unused_argument(p, r, expected)]\ndef lg_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer \{\n"
    + "    return BisonAnswer()\n\}\n")

[test(description = "the driver reads its tables as the drive function's arguments: the while loop of the drive and of its counted twin's names no global variable and no table under a name other than its argument, and no local of the drive is a reference, array, table or pointer initialized from a table argument or a global - a plain grammar, and one with a %nonassoc cell, a reclassify hook, an on_error hook and end_before")]
def test_driver_loop_reads_no_global(t : T?) {
    let plain = loop_globals(dispatch_module(3), "uf`bison`drive")
    t |> equal(plain.issues, "")
    t |> success(plain.loops > 0, "the driver's loop walked")
    t |> equal(plain.names, default<array<string>>)
    t |> equal(plain.tables, default<array<string>>)
    t |> equal(plain.aliases, default<array<string>>)
    var full = replace(dispatch_module(3), "[bison(tokens = Tok, lexer = lx)]\ndef uf",
                       "{LOOP_TABLES_HOOKS}[bison(tokens = Tok, lexer = lx, counted = \"uf_counted\", reclassify = lg_kind, on_error = lg_hook, end_before = true)]\ndef uf")
    full = replace(full, "rule(\"[+()]\")", "rule(\"[+<()]\")")
    full = replace(full, "    rule(\"top\", \"e\")", "    prec_nonassoc(\"'<'\")\n    prec_left(\"'+'\")\n    rule(\"e\", \"e '<' e\") <| $(a, b : int) => a < b ? 1 : 0\n    rule(\"top\", \"e\")")
    t |> success(find(full, "prec_nonassoc") >= 0 && find(full, "lg_hook") >= 0 && find(full, "[+<()]") >= 0, full)
    for (func in ["uf`bison`drive", "uf_counted`bison`drive"]) {
        let got = loop_globals(full, func)
        t |> equal(got.issues, "")
        t |> success(got.loops > 0, "{func}'s loop walked")
        t |> equal(got.names, default<array<string>>, func)
        t |> equal(got.tables, default<array<string>>, func)
        t |> equal(got.aliases, default<array<string>>, func)
    }
    let driver = walk_driver(3, "uf`bison`drive")
    for (col in ["action", "defred", "no_read", "kind_terms", "len", "lhs", "goto", "reduce"]) {
        t |> success(find(driver.text, "bison`tab`{col}") >= 0, "{col} read through its argument")
    }
}

//! the string constants of the expressions it visits: how many and the longest
class private StringCensus : AstVisitor {
    strings : int
    longest : int
    def override preVisitExprConstString(expr : ExprConstString?) : void {
        strings++
        longest = max(longest, length(string(expr.value)))
    }
}

//! per global of the module `text` compiles to: its initializer's text, its string constants and the
//! longest of them; the issues when it does not compile
struct private GlobalInits {
    inits : table<string; tuple<text : string; strings : int; longest : int>>
    issues : string
}

def private global_inits(name, text : string) : GlobalInits {
    var inits : table<string; tuple<text : string; strings : int; longest : int>>
    var issues = ""
    var inscope access <- make_file_access("")
    set_file_source(access, name, text)
    using() $(var mg : ModuleGroup) {
        using() $(var cop : CodeOfPolicies) {
            compile_file(name, access, unsafe(addr(mg)), cop) $(ok; program; errs) {
                issues = ok ? "" : string(errs)
                return if (!ok)
                for_each_global(get_this_module(program)) $(v) {
                    return if (v.init == null)
                    var census = new StringCensus()
                    make_visitor(*census) $(adapter) {
                        visit_expression(v.init, adapter)
                    }
                    inits |> insert(string(v.name), (text = describe(v.init), strings = census.strings, longest = census.longest))
                    unsafe {
                        delete census
                    }
                }
            }
        }
    }
    return <- GlobalInits(inits <- inits, issues = issues)
}

[test(description = "an int table is a few string chunks however many cells it has: every int table global of a 600-production chain and of a sum grammar is one bison_int_table call, no_default alone wrapped in bison_cell_set, every chunk at most BISON_TABLE_CHUNK bytes, never past 8 KB - an AOT build writes each as one C string literal, and MSVC takes at most 16,380 bytes in one - and the chain's action table more than one chunk; the names row stays a literal and no defaulted row is emitted")]
def test_int_tables_are_one_string(t : T?) {
    let got = global_inits("tables.das", dispatch_module(600))
    t |> equal(got.issues, "")
    for (f in ["uf", "ch"]) {
        for (col in ["action", "goto", "kind_terms", "lhs", "len", "defred", "no_read", "no_default"]) {
            let g = got.inits?["{f}`bison`{col}"] ?? (text = "<none>", strings = 0, longest = 0)
            let head = col == "no_default" ? "bison_parser::bison_cell_set(bison_parser::bison_int_table(" : "bison_parser::bison_int_table("
            t |> success(find(g.text, head) >= 0 && (col == "no_default" || find(g.text, "bison_cell_set") < 0), "{f} {col}: {g.text}")
            t |> success(g.longest <= BISON_TABLE_CHUNK && g.longest <= 8192, "{f} {col}: a chunk of {g.longest} bytes")
        }
        t |> success(find(got.inits?["{f}`bison`names"]?.text ?? "", "to_array_move") >= 0, "{f} names")
        t |> success(!key_exists(got.inits, "{f}`bison`defaulted"), "{f}: no defaulted row is emitted, the driver reads no_read")
    }
    let action = got.inits?["ch`bison`action"] ?? (text = "", strings = 0, longest = 0)
    t |> success(action.strings >= 2, "the chain's action table in {action.strings} chunk(s)")
    t |> equal(run_parser(@@calc, "1+2*3"), "7")
}

[test(description = "bison_int_table reads back what bison_pack_ints packed: runs of the table's most frequent cell at the start, inside and at the end - zeros, or -1 as in a goto table - reductions, the accept action and the least int, a table of one value, an empty table, and a table cut into many chunks, each at most BISON_TABLE_CHUNK bytes")]
def test_int_table_round_trip(t : T?) {
    let zeros <- [for (_ in range(1000)); 0]
    let wide <- [for (i in range(20000)); (i * 7919) % 100003 - 50000]
    var cases <- [[0, 0, 3, -1, 0, 0, 0, 2147483647, -300, 0], [5], [-12, 0], [-1, -1, 5, -1, -2147483647 - 1]]
    cases |> push_clone(zeros)
    cases |> push_clone(wide)
    cases |> emplace(default<array<int>>)
    for (c in cases) {
        let p <- bison_pack_ints(c)
        t |> equal(bison_int_table(length(c), p.fill, p.chunks), c, "{p.fill} {p.chunks}")
        for (chunk in p.chunks) {
            t |> success(length(chunk) <= BISON_TABLE_CHUNK && length(chunk) <= 8192, "a chunk of {length(chunk)} bytes")
        }
    }
    let a <- bison_pack_ints([0, 0, 3, -1, 0, 0, 0, 2147483647, -300, 0])
    t |> equal(a.fill, 0)
    t |> equal(a.chunks, ["z2,3,-1,z3,2147483647,-300,z1,"])
    let g <- bison_pack_ints([-1, -1, 5, -1, -1, -1])
    t |> equal(g.fill, -1)
    t |> equal(g.chunks, ["z2,5,z3,"])
    t |> equal(bison_pack_ints(zeros).chunks, ["z1000,"])
    t |> success(length(bison_pack_ints(wide).chunks) > 10, "the wide table in chunks")
}

[test(description = "a grammar with no %nonassoc error cell looks up none: the driver of a sum grammar reads no no_default set on a token's empty cell, and the %nonassoc grammars refuse their chained comparisons")]
def test_no_nonassoc_lookup(t : T?) {
    let got = walk_driver(2, "uf`bison`drive")
    t |> equal(got.issues, "")
    t |> success(find(got.text, "bison`act = bison`tab`action[") >= 0, got.text)
    t |> equal(count(got.text, "no_default"), 0, got.text)
    t |> equal(count(got.text, "key_exists"), 0, got.text)
    for (parse in [@@assoc, @@assoc_consistent, @@assoc_accepting]) {
        t |> equal(run_parser(parse, "1<2<3"), "0 calc.txt:1:4: unexpected '<', expected one of: '+', '^', end of input")
    }
}

[test(description = "an action-less unit production has no reduce function - its reduce is the goto - while a production with an action has one that reads its values out of their slots at the reduce's depth and writes the result in a slot of its stack")]
def test_unit_reduce_has_no_function(t : T?) {
    let unit = walk_driver(2, "uf`bison`red`2")
    t |> equal(unit.issues, "")
    t |> equal(unit.text, "")
    let sum = walk_driver(2, "uf`bison`red`1")
    t |> equal(sum.issues, "")
    t |> success(find(sum.text, "bison`v`") >= 0 && find(sum.text, "bison`depth] <- bison`r") >= 0, sum.text)
}

//! `dispatch_module(2)` with the grammar `ua`, `uf`'s rules over `array<int>` values below an `int` `top`:
//! a value stack of a type that needs a delete, which stays outside the room
def private array_values_module : string {
    let ua = ("[bison(tokens = Tok, lexer = lx)]\ndef ua(var p : Parser) : int \{\n"
        + "    rule(\"top\", \"e\") <| $(a : array<int>) => length(a)\n"
        + "    rule(\"e\", \"e '+' t\") <| $(var a, b : array<int>) : array<int> \{\n        a |> push_from(b)\n        return <- a\n    \}\n"
        + "    rule(\"e\", \"t\")\n"
        + "    rule(\"t\", \"NUM\") <| $(n : FlexToken) : array<int> \{\n        return <- [1]\n    \}\n"
        + "    rule(\"t\", \"'(' e ')'\") <| $(var a : array<int>) : array<int> \{\n        return <- a\n    \}\n\}\n")
    let ui = ("[bison(tokens = Tok, lexer = lx)]\ndef ui(var p : Parser) : int \{\n"
        + "    rule(\"top\", \"e\") <| $(a : int) : int => a * 2\n"
        + "    rule(\"e\", \"e '+' t\") <| $(a, b : int) : int => a + b\n"
        + "    rule(\"e\", \"t\")\n"
        + "    rule(\"t\", \"NUM\") <| $(n : FlexToken) : int => 1\n"
        + "    rule(\"t\", \"'(' e ')'\") <| $(a : int) : int => a\n\}\n")
    let uc = ("[bison(tokens = Tok, lexer = lx)]\ndef uc(var p : Parser) : int \{\n"
        + "    rule(\"s\", \"lst\") <| $(v : int) => v\n"
        + "    rule(\"lst\", \"NUM lst\") <| $(n : FlexToken; a : int) : int => a + 1\n"
        + "    rule(\"lst\", \"\") <| $() : int => 0\n\}\n")
    let ud = ("typedef VI = int\n[bison(tokens = Tok, lexer = lx)]\ndef ud(var p : Parser) : int \{\n"
        + "    rule(\"s\", \"lst\")\n"
        + "    rule(\"s\", \"'(' NUM ')'\") <| $(n : FlexToken) : VI => 7\n"
        + "    rule(\"lst\", \"NUM lst\") <| $(n : FlexToken; a : int) : int => a + 1\n"
        + "    rule(\"lst\", \"\") <| $() : int => 0\n\}\n")
    return dispatch_module(2) + ua + ui + uc + ud
}

//! the text of the function `func` of `array_values_module()`, "" when the module declares none
def private walk_array_values(func : string) : tuple<text : string; issues : string> {
    var text = ""
    let issues = compiled_body("array_values.das", array_values_module(), func) $(body) {
        text = describe(body)
    }
    return (text = text, issues = issues)
}

[test(description = "a reduce function writes with no guard a value of a type the driver never finalizes, as an action declares it for the value's rule - a result (ui, every action declaring int) or an argument (uf, whose results are left to inference and whose arguments are int): their reduce functions write slot depth with no bison_grow; top: e of ua, an int result left to inference that no argument takes, keeps the guard; the types are read over every rule of a class - the empty lst of uc, whose class's least rule s declares nothing, writes with no guard, and the empty lst of ud, whose class is written as VI and as int, keeps the guard")]
def test_value_stacks_in_room(t : T?) {
    for (fn in ["ui`bison`red`0", "ui`bison`red`1", "ui`bison`red`3", "ui`bison`red`4"]) {
        let got = walk_array_values(fn)
        t |> equal(got.issues, "")
        t |> equal(count(got.text, "bison_grow"), 0, "{fn}: {got.text}")
        t |> equal(count(got.text, "bison`depth] <- bison`r"), 1, "{fn}: {got.text}")
    }
    for (fn in ["uf`bison`red`1", "uf`bison`red`3", "uf`bison`red`4"]) {
        let got = walk_driver(2, fn)
        t |> equal(got.issues, "")
        t |> equal(count(got.text, "bison_grow"), 0, "{fn}: {got.text}")
    }
    let inferred = walk_array_values("ua`bison`red`0")
    t |> equal(inferred.issues, "")
    t |> equal(count(inferred.text, "bison_grow"), 1, inferred.text)
    let class_wide = walk_array_values("uc`bison`red`2")
    t |> equal(class_wide.issues, "")
    t |> equal(count(class_wide.text, "bison_grow"), 0, "lst: \"\" shares s's stack, whose rule declares nothing: {class_wide.text}")
    let disagree = walk_array_values("ud`bison`red`3")
    t |> equal(disagree.issues, "")
    t |> equal(count(disagree.text, "bison_grow"), 1, "a class written as VI and as int stays out: {disagree.text}")
}

[test(description = "a reduce function guards its write of a value of a type that needs a delete by the stack's length only when it moved no value out of that stack: over array values e: e '+' t and t: '(' e ')' read a slot of the stack they write, at the reduce's depth or above, and write with no guard; t: NUM reads none of it and keeps the guard")]
def test_reduce_write_guard_only_unread(t : T?) {
    for (fn, guards in ["ua`bison`red`1", "ua`bison`red`4", "ua`bison`red`3"], [0, 0, 1]) {
        let got = walk_array_values(fn)
        t |> equal(got.issues, "")
        t |> equal(count(got.text, "bison_grow"), guards, "{fn}: {got.text}")
        t |> equal(count(got.text, "bison`depth] <- bison`r"), 1, "{fn}: {got.text}")
    }
}

[test(description = "the driver's loop head reads the tables inline: the generated body calls neither lr_action nor lr_no_read_action, nor bison_action or bison_no_read_action; with no token held it reads the no_read row - lr_no_read_action's answer per state, emitted by the macro - and not the defaulted row")]
def test_loop_head_inline(t : T?) {
    let got = walk_driver(2, "uf`bison`drive")
    t |> equal(got.issues, "")
    t |> success(find(got.text, "bison`tab`no_read[") >= 0, "the head reads the no_read row")
    t |> success(find(got.text, "bison`tab`defaulted") < 0, "the head reads no defaulted row")
    for (helper in ["lr_action", "lr_no_read_action", "bison_action", "bison_no_read_action"]) {
        t |> success(find(got.text, helper) < 0, "the body calls {helper}")
    }
}

//! a module whose annotation `[emitted_reduces]`, placed after `[bison]` on the same function, reads the
//! reduce functions `[bison]` added before inference and fails the compile with their census: how many,
//! how many type checks (`stripped_typename`) their code holds and how many times it names the gate
let private REDUCE_CENSUS = (name = "reduce_census.das",
    text = ("options gen2\nmodule reduce_census public\nrequire daslib/ast_boost\nrequire daslib/strings_boost\n"
        + "[function_macro(name=\"emitted_reduces\")]\nclass EmittedReduces : AstFunctionAnnotation \{\n"
        + "    def override apply(var func : FunctionPtr; var group : ModuleGroup; var args : AnnotationArgumentList; var errors : das_string) : bool \{\n"
        + "        var fns = 0\n        var checks = 0\n        var gates = 0\n        var joined = 0\n        var code = 0\n"
        + "        compiling_module() |> for_each_function(\"\") $(fn) \{\n"
        + "            let text = describe(fn.body)\n            code += length(text)\n"
        + "            if (find(string(fn.name), \"`bison`red`\") >= 0) \{\n"
        + "                fns++\n"
        + "                checks += count(text, \"stripped_typename\")\n                gates += count(text, \"`bison`types_agree\")\n"
        + "            \}\n        \}\n"
        + "        for_each_global(compiling_module()) $(v) \{\n"
        + "            if (ends_with(string(v.name), \"`bison`types_agree\")) \{\n"
        + "                joined += count(describe(v.init), \"stripped_typename\") / 2\n"
        + "            \}\n        \}\n"
        + "        errors := \"census: \{fns\} reduce functions, \{checks\} type checks, \{gates\} gate names, \{joined\} joined checks, code \{code\} \"\n"
        + "        return false\n    \}\n\}\n"))

//! a module over `Tok` with `n` more named tokens `T1`..`Tn`, whose `[bison]` grammar `e: NUM | e T1 | ... | e Tn` -
//! one type check per extra rule - is censused by `[emitted_reduces]`
def private census_module(n : int) : string {
    let kinds = join([for (k in range(1, n + 1)); "    T{k}\n"], "")
    let rules = join([for (k in range(1, n + 1)); "    rule(\"e\", \"e T{k}\") <| $(a : int; t : FlexToken) => a + {k}\n"], "")
    let head = "require reduce_census\nenum Tok \{\n    NUM = 256\n{kinds}\}\n"
    return replace(bison_module(head, "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n{rules}"), "lexer = lx)]", "lexer = lx), emitted_reduces]")
}

//! the number after `word ` in `text`, -1 when `word` is not in it
def private number_after(text, word : string) : int {
    let at = find(text, "{word} ")
    return at < 0 ? -1 : to_int(slice(text, at + length(word) + 1))
}

[test(description = "a grammar's emitted code grows with its rules, not with their square: the functions [bison] emits for 16 rules each with a type check are at most twice those for 8 (twice the rules, a constant driver and lexer besides)")]
def test_emitted_code_linear_in_rules(t : T?) {
    let small = compile_issues("census8.das", census_module(8), [REDUCE_CENSUS])
    let large = compile_issues("census16.das", census_module(16), [REDUCE_CENSUS])
    let a = number_after(small, "code")
    let b = number_after(large, "code")
    t |> success(a > 0 && b > 0, "{small}\n{large}")
    t |> success(b <= 2 * a, "8 rules: {a} bytes, 16 rules: {b} bytes")
}

//! the bound of `test_nodes_per_rule_bounded`: the nodes a checked production makes, in the parse,
//! its counted twin and the type checks, with every per-production statement built as a node and the
//! stacks read as the context's fields, an int value passed in its slot, a named token moved out and the
//! value write unguarded after its own stack's read - 313 when the action names its token, 288 when it does
//! not (no read, one gate check); the bound holds both shapes, the named one with 5 to spare, and the
//! smallest statement put back as a template adds 20 at the least
let private NODES_PER_RULE = 318

//! a module whose annotations count the AST nodes `[bison]` makes: `[nodes_mark]`, before it on the same
//! function, reads the gc root count new nodes join, and `[nodes_made]`, after it, fails the compile
//! with the difference - every node the macro allocated, kept or dropped, since none is collected
//! before the module's compile ends
let private NODE_CENSUS = (name = "node_census.das",
    text = ("options gen2\nmodule node_census public\nrequire daslib/ast_boost\nvar private before = 0ul\n"
        + "[function_macro(name=\"nodes_mark\")]\nclass NodesMark : AstFunctionAnnotation \{\n"
        + "    def override apply(var func : FunctionPtr; var group : ModuleGroup; var args : AnnotationArgumentList; var errors : das_string) : bool \{\n"
        + "        before = gc_active_root_count()\n        return true\n    \}\n\}\n"
        + "[function_macro(name=\"nodes_made\")]\nclass NodesMade : AstFunctionAnnotation \{\n"
        + "    def override apply(var func : FunctionPtr; var group : ModuleGroup; var args : AnnotationArgumentList; var errors : das_string) : bool \{\n"
        + "        errors := \"nodes \{int(gc_active_root_count() - before)\} \"\n        return false\n    \}\n\}\n"))

//! `census_module(n)` with `counted`, its `[bison]` between the node census's two annotations
def private node_census_module(n : int) : string {
    let src = replace(census_module(n), "require reduce_census\n", "require node_census\n")
    return replace(replace(src, "[bison(", "[nodes_mark, bison("), "lexer = lx), emitted_reduces]",
                   "lexer = lx, counted = \"calc_counted\"), nodes_made]")
}

[test(description = "the AST nodes [bison] makes per production stay bounded: a production's reduce code in the parse and in its counted twin is built as nodes, not template copies that every node of the module's compile keeps allocated")]
def test_nodes_per_rule_bounded(t : T?) {
    for (shape in ["=> a + ", "=> t.line + a + "]) {
        let small = compile_issues("nodes8.das", replace(node_census_module(8), "=> a + ", shape), [NODE_CENSUS])
        let large = compile_issues("nodes16.das", replace(node_census_module(16), "=> a + ", shape), [NODE_CENSUS])
        let a = number_after(small, "nodes")
        let b = number_after(large, "nodes")
        t |> success(a > 0 && b > a, "{small}\n{large}")
        t |> success((b - a) / 8 <= NODES_PER_RULE, ("{shape}: 8 rules: {a} nodes, 16 rules: {b} nodes, {(b - a) / 8} a rule, bound {NODES_PER_RULE}: "
            + "the nodes [bison] makes per checked production - its reduce code in the parse and in the counted twin, and its type check - "
            + "every one allocated until the module's compile ends. Over the bound, a per-production statement is likely built by a qmacro "
            + "template again; a change that emits more code per production on purpose raises the bound to its new count, with the reason, in the same commit"))
    }
}

[test(description = "equal type checks are joined once: two token pass-throughs into one rule make one check in the gate's constant, while the driver still asserts each")]
def test_equal_checks_joined_once(t : T?) {
    let head = "require reduce_census\nenum Tok \{\n    NUM = 256\n    ID\n\}\n"
    let body = ("    rule(\"top\", \"e\") <| $(a : FlexToken) => a.line\n"
        + "    rule(\"e\", \"'x' NUM\") <| $(n : FlexToken) => n\n    rule(\"e\", \"NUM\")\n    rule(\"e\", \"ID\")\n    root(\"top\")\n")
    let src = replace(bison_module(head, body), "lexer = lx)]", "lexer = lx), emitted_reduces]")
    t |> has_issue(compile_issues("joined.das", src, [REDUCE_CENSUS]), "1 joined checks")
}

[test(description = "the type checks' gate costs a reduce function one name: before inference no reduce function's code holds a type check, each names the one constant the checks' conjunction initializes, and the driver still reports a check that fails")]
def test_reduce_gate_is_one_name(t : T?) {
    let body = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n"
        + "    rule(\"e\", \"e NUM\") <| $(a : int; n : FlexToken) => a + 1\n"
        + "    rule(\"e\", \"e '+' NUM\") <| $(a : int; n : FlexToken) => a + 2\n"
        + "    rule(\"e\", \"e '-' NUM\") <| $(a : int; n : FlexToken) => a - 1\n"
        + "    rule(\"e\", \"s\")\n    rule(\"s\", \"'x'\") <| $() => 5\n")
    let src = replace(bison_module("require reduce_census\n{TOK_ENUM}", body), "lexer = lx)]", "lexer = lx), emitted_reduces]")
    let issues = compile_issues("census.das", src, [REDUCE_CENSUS])
    t |> has_issue(issues, "census: 5 reduce functions, 0 type checks, 5 gate names, 5 joined checks")
    let wrong = replace(body, "=> a - 1", "=> \"one\"")
    let failed = compile_issues("census2.das", grammar_module(wrong))
    t |> has_issue(failed, "rule(\"e\", \"e '-' NUM\"): the action returns another type than the one of rule(\"e\", \"NUM\")")
    t |> equal(count(failed, "error["), 1, failed)
}

[test(description = "a token passed on is checked against the rule's type as the lexer's token type: a token where the rule's first action makes an int fails at the rule's line with the check alone, a token where it makes a token compiles")]
def test_token_pass_through_check(t : T?) {
    let bad = ("    rule(\"top\", \"e\") <| $(a : int) => a\n    rule(\"e\", \"'x'\") <| $() => 1\n"
        + "    rule(\"e\", \"NUM\")\n    root(\"top\")\n")
    let issues = compile_issues("tokpass.das", grammar_module(bad))
    t |> has_issue(issues, "rule(\"e\", \"NUM\"): the value passed on is not of the type of rule(\"e\", \"'x'\")")
    t |> has_issue(issues, "tokpass.das:17:")
    t |> equal(count(issues, "error["), 1, issues)
    let good = ("    rule(\"top\", \"e\") <| $(a : FlexToken) => a.line\n"
        + "    rule(\"e\", \"'x' NUM\") <| $(n : FlexToken) => n\n    rule(\"e\", \"NUM\")\n    root(\"top\")\n")
    t |> equal(compile_issues("tokpass2.das", grammar_module(good)), "")
}

[test(description = "a counted twin gates on its grammar's type checks too: a mistyped grammar with counted = \"...\" fails with the check's message alone, no error inside the twin's reduce functions or driver")]
def test_counted_twin_type_mismatch(t : T?) {
    let body = ("    rule(\"top\", \"e\") <| $(a : int) => a\n    rule(\"s\", \"'x'\") <| $() => \"s\"\n"
        + "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n    rule(\"e\", \"s\")\n    root(\"top\")\n")
    let src = replace(grammar_module(body), "lexer = lx)]", "lexer = lx, counted = \"calc_counted\")]")
    let issues = compile_issues("twin.das", src)
    t |> has_issue(issues, "rule(\"e\", \"s\"): the value passed on is not of the type of rule(\"e\", \"NUM\")")
    t |> equal(count(issues, "error["), 1, issues)
}

[test(description = "a [bison] function whose parser argument is generic fails at the annotation with one error that says so, for auto and auto(P), not with errors inside the generated stacks")]
def test_generic_parser_refused(t : T?) {
    for (tp in ["auto", "auto(P)"]) {
        let src = replace(grammar_module("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n"), "var p : Parser", "var p : {tp}")
        let issues = compile_issues("generic.das", src)
        t |> has_issue(issues, "[bison] calc: the parser argument is generic; a [bison] parser takes one parser struct")
        t |> equal(count(issues, "error["), 1, issues)
    }
}

[test(description = "a unit class whose rules' types disagree fails the compile with the check's message alone: no error inside the generated driver at another rule's site")]
def test_unit_class_type_mismatch(t : T?) {
    let body = ("    rule(\"top\", \"e\") <| $(a : int) => a\n    rule(\"s\", \"'x'\") <| $() => \"s\"\n"
        + "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n    rule(\"e\", \"s\")\n    root(\"top\")\n")
    let issues = compile_issues("mism.das", grammar_module(body))
    t |> has_issue(issues, "rule(\"e\", \"s\"): the value passed on is not of the type of rule(\"e\", \"NUM\")")
    t |> has_issue(issues, "mism.das:18:")
    t |> equal(count(issues, "error["), 1, issues)
}

//! the counters of a parse of `src` by `al_counted` over a fresh context, by name
def private al_counts(src : string) : table<string; int64> {
    var p : AlParser
    al_open(p, src)
    var ctx <- make_al_counted_stacks(0)
    al_counted_with(p, ctx)
    var out : table<string; int64>
    for (c in each(BisonCount.turns)) {
        break if (c == BisonCount.total)
        out |> insert("{c}", ctx.counts[int(c)])
    }
    return <- out
}

[test(description = "counters = true adds up the driver's operations in the parse context's counts: the exact totals of a 2,001-token sum with unit chains and default reductions, and of a refused parse")]
def test_operation_counts(t : T?) {
    let got <- al_counts(repeat("1 + 2 * 3 + ", 333) + "(4)")
    t |> equal(typeinfo sizeof(type<BisonCounts>), 8 * int(BisonCount.total))
    let sum <- {
        "turns" => 4672l, "defred_reads" => 0l, "defaulted_reads" => 4004l, "lexer_calls" => 2002l,
        "action_reads" => 2670l, "shifts" => 2001l, "reductions" => 2670l, "free_units" => 670l,
        "action_calls" => 1999l, "goto_reads" => 2670l, "dispatch_tests" => 0l,
        "state_writes" => 4671l, "token_writes" => 2001l, "token_reads" => 1000l, "value_reads" => 1999l,
        "value_writes" => 2000l, "saved_writes" => 2667l, "refusals" => 0l, "accepts" => 1l
    }
    for (k, v in keys(sum), values(sum)) {
        t |> equal(got?[k] ?? -1l, v, k)
    }
    let bad <- al_counts("1 + + 2")
    let refused <- {
        "turns" => 6l, "defred_reads" => 1l, "defaulted_reads" => 5l, "lexer_calls" => 3l,
        "action_reads" => 4l, "shifts" => 2l, "reductions" => 3l, "free_units" => 2l,
        "action_calls" => 1l, "goto_reads" => 3l, "dispatch_tests" => 0l,
        "state_writes" => 5l, "token_writes" => 2l, "token_reads" => 1l, "value_reads" => 0l,
        "value_writes" => 1l, "saved_writes" => 1l, "refusals" => 1l, "accepts" => 0l
    }
    for (k, v in keys(refused), values(refused)) {
        t |> equal(bad?[k] ?? -1l, v, k)
    }
    let grows = int(BisonCount.stack_grows)
    t |> success((got?["stack_grows"] ?? 0l) > 0l, "a fresh context's stacks grow")
    var p : AlParser
    var ctx <- make_al_counted_stacks(0)
    for (src in ["1 + 2 * 3", "1 + + 2", "(((1 + 2)))"]) {
        al_open(p, src)
        al_counted_with(p, ctx)
        let before = ctx.counts[grows]
        al_open(p, src)
        al_counted_with(p, ctx)
        t |> equal(ctx.counts[grows] - before, 0l, "a parse no deeper than the one before grows no stack: '{src}'")
    }
}

[test(description = "counted = \"name\" emits a second parse function over the same rules with counters on: it gives the value of the annotated function, and its counts equal those of the same rules written out again under counters = true, on an accepted and on a refused input; the annotated function stays uncounted")]
def test_counted_twin(t : T?) {
    for (src in [repeat("1 + 2 * 3 + ", 333) + "(4)", "1 + + 2"]) {
        var p : AlParser
        al_open(p, src)
        let plain = al_reserved(p)
        al_open(p, src)
        var ctx <- make_al_reserved_counted_stacks(0)
        t |> equal(al_reserved_counted_with(p, ctx), plain)
        var inscope want <- al_counts(src)
        for (c in each(BisonCount.turns)) {
            break if (c == BisonCount.total)
            t |> equal(ctx.counts[int(c)], want?["{c}"] ?? -1l, "{c} '{src}'")
        }
    }
    t |> success(!(typeinfo has_field<counts>(make_al_reserved_stacks(0))), "the annotated function's context has no counts")
}

//! a module of a grammar whose function carries `hot_path`, over a hand lexer that allocates
//! nothing, with an allocating `hot_path` control beside it
let private HOT_MODULE = "options gen2\nrequire bison/bison_macro\nrequire strings\nrequire daslib/perf_lint\n\n//! a hand lexer's token: the fields the driver reads\nstruct HotToken \{\n    kind : int\n    line : int\n    col : int\n    value : int\n\}\n\n//! a hand lexer that allocates nothing per token\nstruct HotLexer \{\n    src : array<int>\n    pos : int\n    line : int\n    col : int\n    tok : HotToken\n    failed : bool\n    err : string\n    file : string\n\}\n\nstruct HotParser : ParserStatus \{\n    lexer : HotLexer\n\}\n\nenum HotTok \{\n    NUM = 256\n\}\n\n//! one token per call: a digit, or a byte of its own kind\ndef hot_scan(var lx : HotLexer) : bool \{\n    return false if (lx.pos >= length(lx.src))\n    let c = lx.src[lx.pos]\n    lx.tok = HotToken(kind = is_number(c) ? int(HotTok.NUM) : c, line = 1, col = lx.pos + 1, value = c - '0')\n    lx.pos++\n    return true\n\}\n\n[bison(tokens = HotTok, lexer = hot_scan), hot_path]\ndef hot_calc(var p : HotParser) : int \{\n    prec_left(\"+\")\n    prec_left(\"*\")\n    rule(\"e\", \"e '+' e\") <| $(a, b : int) => a + b\n    rule(\"e\", \"e '*' e\") <| $(a, b : int) => a * b\n    rule(\"e\", \"'(' e ')'\")\n    rule(\"e\", \"NUM\") <| $(t : HotToken) => t.value\n\}\n\n//! the control: an allocation the lint must report\n[hot_path]\ndef hot_control(var a : array<int>) \{\n    a |> push(1)\n\}\n"

//! an `on_error` hook of `HOT_MODULE`'s parser that words nothing
let private HOT_HOOK = "//! a hook that words nothing\n[cold_path, unused_argument(p, r, expected)]\ndef hot_hook(p : HotParser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer \{\n    return BisonAnswer()\n\}\n\n"

//! `HOT_MODULE`'s `NUM` rule, and the same rule with an action that refuses a zero
let private HOT_PLAIN_NUM = "rule(\"e\", \"NUM\") <| $(t : HotToken) => t.value"
let private HOT_REFUSING = "rule(\"e\", \"NUM\") <| $(t : HotToken) : int \{\n        bison_refuse(p, \"zero\") if (t.value == 0)\n        return t.value\n    \}"

[test(description = "the driver passes the hot-path lint - plain, with end_before = true, with an on_error hook, with a refusing action, with counters, and with all of them - compiled in a module that requires bison_macro alone: with hot_path on a [bison] function over a lexer and actions that allocate nothing, the perf lint reports nothing in the generated driver - no push, pop, emplace, clear or resize per token, the failure paths cold - while it reports the allocating control beside it")]
def test_driver_hot_path_lint(t : T?) {
    let none : array<VirtualFile>
    let issues = compile_issues("hot_driver.das", HOT_MODULE, none, true)
    t |> has_issue(issues, "hot_control")
    t |> equal(count(issues, "31208"), 1, issues)
    let ending = replace(HOT_MODULE, "lexer = hot_scan)", "lexer = hot_scan, end_before = true)")
    t |> success(ending != HOT_MODULE)
    let ending_issues = compile_issues("hot_driver_end.das", ending, none, true)
    t |> has_issue(ending_issues, "hot_control")
    t |> equal(count(ending_issues, "31208"), 1, ending_issues)
    t |> success(find(HOT_MODULE, HOT_PLAIN_NUM) >= 0)
    var inscope configs <- [
        replace(replace(HOT_MODULE, "lexer = hot_scan)", "lexer = hot_scan, on_error = hot_hook)"), "[bison(", "{HOT_HOOK}[bison("),
        replace(HOT_MODULE, HOT_PLAIN_NUM, HOT_REFUSING),
        replace(HOT_MODULE, "lexer = hot_scan)", "lexer = hot_scan, counters = true)"),
        replace(replace(replace(HOT_MODULE, "lexer = hot_scan)", "lexer = hot_scan, on_error = hot_hook, end_before = true, counters = true)"),
                        "[bison(", "{HOT_HOOK}[bison("), HOT_PLAIN_NUM, HOT_REFUSING)]
    for (i, text in count(), configs) {
        t |> success(text != HOT_MODULE, "config {i}")
        let issues_i = compile_issues("hot_driver_{i}.das", text, none, true)
        t |> has_issue(issues_i, "hot_control")
        t |> equal(count(issues_i, "31208"), 1, issues_i)
    }
}

//! `HOT_MODULE` under `daslib/ast_verify` in place of the perf lint, with an exported caller of `hot_calc`: a main
//! program keeps only what an export reaches, so without it the drive and the functions it calls are gone before
//! the verifier walks the module
let private LOCATED_MODULE = (replace(HOT_MODULE, "require daslib/perf_lint", "require daslib/ast_verify")
    + "\n[export]\ndef located_main() : int \{\n    var p : HotParser\n    return hot_calc(p)\n\}\n")

//! a `%bison~` grammar over a flex lexer under `daslib/ast_verify`, with an exported caller
let private LOCATED_READER = ("options gen2\nrequire daslib/ast_verify\nrequire strings\nrequire flex/flex_macro\n"
    + "require bison/bison_macro\n\nenum RdTok \{\n    NUM = 256\n\}\n\n[flex]\ndef rd_lex(var lx : FlexLexer) : bool \{\n"
    + "    rule(\"[0-9]+\") \{\n        lx |> emit(RdTok.NUM)\n    \}\n    rule(\"[+()]\") \{\n"
    + "        lx |> emit(first_character(text(lx)))\n    \}\n\}\n\n"
    + "%bison~ rd_calc : int, tokens = RdTok, lexer = rd_lex\n%left '+'\n%rules\n"
    + "e : e '+' e \{ $$ = $1 + $3 \}\n  | '(' e ')' \{ $$ = $2 \}\n  | NUM \{ $$ = to_int(text(p.lexer, $1)) \}\n  ;\n%%\n\n"
    + "[export]\ndef located_main() : int \{\n    var p : Parser\n    return rd_calc(p)\n\}\n")

[test(description = "every node the macro generates carries a source location: a [bison] grammar called from an export - plain, with end_before = true, an on_error hook with positions and state_items, a refusing action, counters, all of them, reclassify, a counted twin, stack_reserve, both non-default default_reduction modes, %nonassoc precedence, a value that owns heap data, and the %bison~ reader - compiles clean under daslib/ast_verify, whose post-infer walk reports a type, variable or expression with no location in the reduce functions, room_grow and the drive")]
def test_generated_nodes_located(t : T?) {
    let none : array<VirtualFile>
    let m = LOCATED_MODULE
    let args = "lexer = hot_scan)"
    let owned = ("    rule(\"e\", \"'(' l ')'\") <| $(var l : array<int>) : int \{\n        let n = length(l)\n        delete l\n"
        + "        return n\n    \}\n    rule(\"l\", \"l NUM\") <| $(var l : array<int>; t : HotToken) : array<int> \{\n"
        + "        l |> push(t.value)\n        return <- l\n    \}\n    rule(\"l\", \"NUM\") <| $(t : HotToken) => [t.value]\n")
    let retag = "def hot_retag(p : HotParser) : int => p.lexer.tok.kind\n\n"
    var inscope configs <- [
        m,
        replace(m, args, "lexer = hot_scan, end_before = true)"),
        replace(replace(m, args, "lexer = hot_scan, on_error = hot_hook, positions = true, state_items = \"hot_items\")"), "[bison(", "{HOT_HOOK}[bison("),
        replace(m, HOT_PLAIN_NUM, HOT_REFUSING),
        replace(m, args, "lexer = hot_scan, counters = true)"),
        replace(replace(replace(m, args, "lexer = hot_scan, on_error = hot_hook, positions = true, end_before = true, counters = true)"),
                        "[bison(", "{HOT_HOOK}[bison("), HOT_PLAIN_NUM, HOT_REFUSING),
        replace(replace(m, args, "lexer = hot_scan, reclassify = hot_retag)"), "[bison(", "{retag}[bison("),
        replace(replace(m, args, "lexer = hot_scan, counted = \"hot_counted\")"), "return hot_calc(p)", "return hot_calc(p) + hot_counted(p)"),
        replace(m, args, "lexer = hot_scan, stack_reserve = 64)"),
        replace(m, args, "lexer = hot_scan, default_reduction = \"consistent\")"),
        replace(m, args, "lexer = hot_scan, default_reduction = \"accepting\")"),
        replace(m, "prec_left(\"+\")", "prec_nonassoc(\"+\")"),
        replace(m, "    rule(\"e\", \"'(' e ')'\")\n", owned),
        LOCATED_READER]
    for (i, text in count(), configs) {
        t |> success(i == 0 || text != m, "config {i}")
        t |> equal(compile_issues("located_{i}.das", text, none), "", "config {i}")
    }
}

[test(description = "the driver works on its context in place: the generated driver and a reduce function name no push, pop, emplace, clear or resize of an array and no move of the context - a write past a stack's length calls the cold bison_grow: the driver's for the room's stacks, a reduce function's for a value stack of a type that needs a delete, none for one of a type that needs none - and the driver marks the context in use and releases it")]
def test_stacks_in_place(t : T?) {
    let driver = walk_driver(2, "uf`bison`drive")
    t |> equal(driver.issues, "")
    let reduce = walk_array_values("ua`bison`red`3")
    t |> equal(reduce.issues, "")
    for (text in [driver.text, reduce.text]) {
        for (op in ["push", "pop", "emplace", "clear", "resize", "bison_pop"]) {
            t |> success(find(text, "{op}(") < 0 && find(text, "`{op}`") < 0, "{op} in {text}")
        }
        t |> success(find(text, "bison_grow") >= 0, "the slot write's cold path")
    }
    let in_room = walk_array_values("ui`bison`red`3")
    t |> equal(in_room.issues, "")
    t |> success(find(in_room.text, "bison_grow") < 0, "no cold path in a reduce over a declared int stack: {in_room.text}")
    t |> success(count(driver.text, "<- bison`s") == count(driver.text, "<- bison`s.") && find(driver.text, "bison`s <-") < 0, "the context moved")
    t |> success(find(driver.text, "bison`busy") >= 0, "the in-use mark")
}

[test(description = "the driver and a reduce function read and write every stack as a field of the context argument - one interpreter node per read at a local index - and bind no stack to a local: each stack name in their code follows `bison`s.` or, in the nested branch, `bison`fresh.`")]
def test_stacks_read_off_context(t : T?) {
    let driver = walk_driver(2, "uf`bison`drive")
    t |> equal(driver.issues, "")
    let reduce = walk_driver(2, "uf`bison`red`1")
    t |> equal(reduce.issues, "")
    for (text in [driver.text, reduce.text]) {
        for (name in ["bison`states", "bison`toks", "bison`saved", "bison`v`"]) {
            let named = count(text, name)
            let fields = count(text, "bison`s.{name}") + count(text, "bison`fresh.{name}")
            t |> equal(named, fields, "{name} named outside the context's fields in {text}")
        }
    }
    t |> success(count(driver.text, "bison`s.bison`states[") > 0, driver.text)
    t |> success(count(reduce.text, "bison`s.bison`v`") > 0, reduce.text)
}

//! the int locals of the expressions it visits bound from an element read: as a copy of the element,
//! a reference read (`copies`), or as a value read (`values`), each with its text
class private BoundReads : AstVisitor {
    copies : array<string>
    values : array<string>
    def bound(name : string; init : Expression?) : void {
        return if (!(init is ExprAt) || init._type == null || init._type.baseType != Type.tInt)
        if (init._type.flags.ref) {
            copies |> push("{name} = {describe(init)}")
        } else {
            values |> push("{name} = {describe(init)}")
        }
    }
    def override preVisitExprLetVariableInit(expr : ExprLet?; arg : VariablePtr; init : ExpressionPtr) : void {
        bound(string(arg.name), init)
    }
    def override preVisitExprCopy(expr : ExprCopy?) : void {
        if (expr.left is ExprVar) {
            bound(describe(expr.left), expr.right)
        }
    }
}

//! the element reads the function `func` of `dispatch_module(3)` binds to int locals, by form; the
//! accept's `bison`root`, once a parse, takes the root's value of whatever type it has
def private bound_reads(func : string) : tuple<copies : array<string>; values : array<string>; text : string; issues : string> {
    var copies, values : array<string>
    var text = ""
    let issues = compiled_body("bound.das", dispatch_module(3), func) $(body) {
        text = describe(body)
        var walker = new BoundReads()
        make_visitor(*walker) $(adapter) {
            body |> visit(adapter)
        }
        copies |> push_from(walker.copies)
        values |> push_from(walker.values)
        unsafe {
            delete walker
        }
    }
    return (copies <- copies, values <- values, text = text, issues = issues)
}

[test(description = "the driver binds every int element it reads to a local as a value read, never as a copy of the element - one typed set over one fused read in the interpreter - keeps the top state in a local across turns instead of reading states[sp - 1] each turn, and reads the default reduce only on the paths that take it: an empty cell or a kind the grammar does not know, at each place the cell's rule is spelled")]
def test_driver_reads_elements_as_values(t : T?) {
    let got = bound_reads("uf`bison`drive")
    t |> equal(got.issues, "")
    var inscope per_turn <- [for (c in got.copies); c; where !starts_with(c, "bison`root = ")]
    t |> equal(per_turn, default<array<string>>, "{got.copies}")
    for (name in ["bison`def", "bison`act", "bison`n", "bison`top"]) {
        t |> success(!empty([for (v in got.values); v; where starts_with(v, "{name} = ")]), "{name} read as a value: {got.values}")
    }
    t |> equal(count(got.text, "bison`states[bison`sp - 1]"), 0, got.text)
    // the cell's rule at the head's read, the bound's read, the resume and a reduce's end, each reading the
    // default reduce on its empty-cell and unknown-kind paths, and a unit chain's step on its empty-cell path
    t |> equal(count(got.text, "let bison`def"), 9, got.text)
}

//! the `length` guards of the expressions it visits outside a room gate (`bison`room`, the shift's
//! stacks' one guard), and the room gates
class private GrowGuards : AstVisitor {
    room : int
    rooms : int
    bare : array<string>
    def override preVisitExprIfThenElse(expr : ExprIfThenElse?) : void {
        let cond = describe(expr.cond)
        if (find(cond, ">= bison`room") >= 0) {
            rooms++
            room++
        } elif (room == 0 && find(cond, "length(") >= 0 && find(cond, "< bison`room") < 0) {
            bare |> push(cond)
        }
    }
    def override visitExprIfThenElse(var expr : ExprIfThenElse?) : ExpressionPtr {
        if (find(describe(expr.cond), ">= bison`room") >= 0) {
            room--
        }
        return expr
    }
}

[test(description = "a shift and a reduce guard their slot writes in the state, token and position stacks by one compare of two locals, the slot against the shortest of the stacks' lengths, and the read-time states and positions a reduce keeps take no guard: the drive tests no stack's length outside that guard")]
def test_driver_one_guard_per_shift(t : T?) {
    for (positions in [false, true]) {
        var src = dispatch_module(3)
        if (positions) {
            src = replace(src, "[bison(tokens = Tok, lexer = lx)]\ndef uf", "{LOOP_TABLES_HOOKS}[bison(tokens = Tok, lexer = lx, positions = true, on_error = lg_hook)]\ndef uf")
            t |> success(src != dispatch_module(3))
        }
        var inscope bare : array<string>
        var rooms = 0
        let issues = compiled_body("guards.das", src, "uf`bison`drive") $(body) {
            var walker = new GrowGuards()
            make_visitor(*walker) $(adapter) {
                body |> visit(adapter)
            }
            bare |> push_from(walker.bare)
            rooms = walker.rooms
            unsafe {
                delete walker
            }
        }
        t |> equal(issues, "")
        t |> equal(rooms, 2, "positions {positions}")
        t |> equal(bare, default<array<string>>, "positions {positions}")
    }
}

[test(description = "the driver maps a token kind to its terminal at the site, with the kind map's length a constant: neither the drive nor its counted twin, with a reclassify hook and an on_error hook, calls bison_terminal or reads the kind map's length")]
def test_driver_terminal_inline(t : T?) {
    let full = replace(dispatch_module(3), "[bison(tokens = Tok, lexer = lx)]\ndef uf",
                       "{LOOP_TABLES_HOOKS}[bison(tokens = Tok, lexer = lx, counted = \"uf_counted\", reclassify = lg_kind, on_error = lg_hook)]\ndef uf")
    t |> success(find(full, "lg_hook") >= 0)
    for (func in ["uf`bison`drive", "uf_counted`bison`drive"]) {
        var text = ""
        let issues = compiled_body("terminal.das", full, func) $(body) {
            text = describe(body)
        }
        t |> equal(issues, "")
        t |> success(find(text, "kind_read") >= 0, "{func}: the kind read at the site")
        t |> equal(count(text, "bison_terminal"), 0, text)
        t |> equal(count(text, "length(bison`tab`kind_terms)"), 0, text)
    }
}

[test(description = "a reduce reads only the values its action names: the action of t: NUM takes its token and never names it, so its reduce function reads no token slot and calls the action on the parser alone; e: e '+' t names both int values and passes both slots to the action, moving neither out; a value of a type the driver may finalize is moved out")]
def test_reduce_loads_named_values(t : T?) {
    let unnamed = walk_driver(2, "uf`bison`red`3")
    t |> equal(unnamed.issues, "")
    t |> equal(count(unnamed.text, "bison`toks"), 0, unnamed.text)
    t |> equal(count(unnamed.text, "bison`a0"), 0, unnamed.text)
    let named = walk_driver(2, "uf`bison`red`1")
    t |> equal(count(named.text, "<- bison`s.bison`v`"), 0, named.text)
    t |> equal(count(named.text, "bison`s.bison`v`1[bison`depth]"), 2, named.text)
    t |> equal(count(named.text, "bison`s.bison`v`1[(bison`depth + 2)]"), 1, named.text)
    var arrays = dispatch_module(2)
    for (from, to in ["$(a : int) => a\n    rule(\"e\", \"e '+' t\") <| $(a, b : int) => a + b", "rule(\"e\", \"t\")\n", "rule(\"t\", \"'(' e ')'\") <| $(a : int) => a"],
                     ["$(a : array<int>) => length(a)\n    rule(\"e\", \"e '+' t\") <| $(a : array<int>; b : int) : array<int> \{\n        var r <- a\n        r |> push(b)\n        return <- r\n    \}",
                      "rule(\"e\", \"t\") <| $(b : int) : array<int> \{\n        return <- [b]\n    \}\n", "rule(\"t\", \"'(' e ')'\") <| $(a : array<int>) => length(a)"]) {
        t |> success(find(arrays, from) >= 0, from)
        arrays = replace(arrays, from, to)
    }
    var moved = ""
    let issues = compiled_body("moved.das", arrays, "uf`bison`red`1") $(body) {
        moved = describe(body)
    }
    t |> equal(issues, "")
    t |> equal(count(moved, "<- bison`s.bison`v`"), 1, moved)
}

//! a grammar module that parses from a global initializer declared after its `[bison]` function and
//! from its own `[init]`, each panicking unless the value is right
let private INIT_GMOD = "options gen2\nmodule init_gmod public\nrequire bison/bison_macro\nrequire strings\n\n//! a hand lexer's token: the fields the driver reads\nstruct InitToken \{\n    kind : int\n    line : int\n    col : int\n    value : int\n\}\n\n//! a hand lexer over a string: one digit or one byte per token, blanks skipped\nstruct InitLexer \{\n    src : string\n    pos : int\n    line : int\n    col : int\n    tok : InitToken\n    failed : bool\n    err : string\n    file : string\n\}\n\nstruct InitParser : ParserStatus \{\n    lexer : InitLexer\n\}\n\nenum InitTok \{\n    NUM = 256\n\}\n\ndef init_scan(var lx : InitLexer) : bool \{\n    while (lx.pos < length(lx.src) && character_at(lx.src, lx.pos) == ' ') \{\n        lx.pos++\n    \}\n    return false if (lx.pos >= length(lx.src))\n    let c = character_at(lx.src, lx.pos)\n    lx.tok = InitToken(kind = is_number(c) ? int(InitTok.NUM) : c, line = 1, col = lx.pos + 1, value = c - '0')\n    lx.pos++\n    return true\n\}\n\n[bison(tokens = InitTok, lexer = init_scan)]\ndef init_calc(var p : InitParser) : int \{\n    prec_left(\"+\")\n    rule(\"e\", \"e '+' e\") <| $(a, b : int) => a + b\n    rule(\"e\", \"'(' e ')'\")\n    rule(\"e\", \"NUM\") <| $(t : InitToken) => t.value\n\}\n\n//! `src`'s value, a panic unless it is `want`\ndef parsed(src : string; want : int) : int \{\n    var p : InitParser\n    p.lexer.src = src\n    let v = init_calc(p)\n    if (p.failed || v != want) \{\n        panic(\"\{src\}: \{v\} \{p.err\}\")\n    \}\n    return v\n\}\n\nlet g_own = parsed(\"1 + (2 + 3)\", 6)\nvar g_own_init = 0\n\n[init]\ndef own_init() \{\n    g_own_init = parsed(\"(1 + 2) + 3\", 6)\n\}\n"

//! a module that requires the grammar module and parses from its own global initializer and `[init]`
let private INIT_USER = "options gen2\nrequire init_gmod\n\nlet g_other = parsed(\"1 + (2 + 3)\", 6)\nvar g_other_init = 0\n\n[init]\ndef other_init() \{\n    g_other_init = parsed(\"2 + 3\", 5)\n\}\n"

[test(description = "the generated globals a parse reads exist before any user code runs: the grammar module parses from a global initializer after its function and from its own [init], and a module that requires it parses from its global initializer and its [init] - none reads an empty reduce table")]
def test_parse_at_module_start(t : T?) {
    let none : array<VirtualFile>
    t |> equal(start_issues("init_gmod.das", INIT_GMOD, none), "")
    t |> equal(start_issues("init_user.das", INIT_USER, [(name = "init_gmod.das", text = INIT_GMOD)]), "")
}

var private cn_inner : AlParser

//! `src` parsed by `cn_calc` on a kept parser, from inside an action of a running `cn_calc` parse
def cn_nested(src : string) : int {
    al_open(cn_inner, src)
    return cn_calc(cn_inner)
}

// `al_calc` counting its operations, its `@` parsed by a nested parse of itself
[bison(tokens = AlTok, lexer = al_scan, counters = true)]
def cn_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
    rule("f", "'@'") <| $() => cn_nested(p.nested)
}

[test(description = "<func>_counts() counts the parses over the global context alone: a parse started inside an action runs on a fresh context whose counts are dropped, so the outer parse's accept, shifts and lexer calls are the counts whatever its nested parse did")]
def test_counts_exclude_nested(t : T?) {
    var p : AlParser
    al_open(p, "1 + @")
    p.nested = "2 + 3 * 4"
    let before = cn_calc_counts()
    t |> equal(cn_calc(p), 15)
    let after = cn_calc_counts()
    t |> equal(after[int(BisonCount.accepts)] - before[int(BisonCount.accepts)], 1l)
    t |> equal(after[int(BisonCount.shifts)] - before[int(BisonCount.shifts)], 3l)
    t |> equal(after[int(BisonCount.lexer_calls)] - before[int(BisonCount.lexer_calls)], 4l)
}

var private gr_inner : AlParser

//! `src` parsed by `gr_calc` on a kept parser, from inside an action of a running `gr_calc` parse
def gr_nested(src : string) : int {
    al_open(gr_inner, src)
    return gr_calc(gr_inner)
}

// `al_calc` with every stack reserved to one entry, so a parse grows its stacks while reductions run,
// its `@` parsed by a nested parse of itself
[bison(tokens = AlTok, lexer = al_scan, counters = true, stack_reserve = 1)]
def gr_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "t '*' f") <| $(a, b : int) => a * b
    rule("t", "f")
    rule("f", "NUM") <| $(n : AlToken) => n.value
    rule("f", "'(' e ')'")
    rule("f", "'@'") <| $() => gr_nested(p.nested)
}

[test(description = "stacks read as the context's fields stay right across a grow: with every stack reserved to one entry, a deep parse grows its stacks between the reduces of nested parentheses, and a parse started from an action grows its own fresh context while the outer parse holds its slots; both values are right")]
def test_stacks_grow_mid_parse(t : T?) {
    var p : AlParser
    al_open(p, "((((1 + 2) * (3 + @))))")
    p.nested = "(((4 * (5 + 6))))"
    let before = gr_calc_counts()
    t |> equal(gr_calc(p), 141)
    t |> success(!p.failed, p.err)
    let after = gr_calc_counts()
    t |> success(after[int(BisonCount.stack_grows)] - before[int(BisonCount.stack_grows)] > 0l, "the outer parse grew its stacks")
    al_open(p, "(((1 + 2) * 3) + @) * 2")
    p.nested = "((7))"
    t |> equal(gr_calc(p), 32)
}

var private gz_inner : AlParser

//! `src` parsed by `gz_calc` on a kept parser, from inside an action of a running `gz_calc` parse
def gz_nested(src : string) : int {
    al_open(gz_inner, src)
    return gz_calc(gz_inner)
}

//! `?` read as `+` after an action
def gz_kind(p : AlParser) : int => p.lexer.tok.kind == '?' ? '+' : p.lexer.tok.kind

//! a refused `#` taken as `+`
[unused_argument(p, r, expected)]
def gz_hook(p : AlParser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer => BisonAnswer(kind = '+')

// every stack reserved to one entry and the position stack kept: shifts, empty reduces after each
// number, a nested parse from `@`, a reclassified `?` and a substituted `#` all grow the stacks
[bison(tokens = AlTok, lexer = al_scan, counters = true, stack_reserve = 1, positions = true, reclassify = gz_kind, on_error = gz_hook)]
def gz_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM opt") <| $(n : AlToken; o : int) => n.value + o
    rule("t", "'(' e ')'")
    rule("t", "'@'") <| $() => gz_nested(p.nested)
    rule("opt", "") <| $() => 0
}

// `gz_calc` without the nested parse, its context made at any reserve
[bison(tokens = AlTok, lexer = al_scan, counters = true, stack_reserve = 2, positions = true, reclassify = gz_kind, on_error = gz_hook)]
def gz2_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM opt") <| $(n : AlToken; o : int) => n.value + o
    rule("t", "'(' e ')'")
    rule("opt", "") <| $() => 0
}

//! the growth counters of a parse of `src` on a fresh context reserved to `reserve` entries: by
//! `gz2_calc` with positions, by `al_counted` without: (stack grows, room resets)
def private gz_growth(src : string; reserve : int; positions : bool) : tuple<grows : int64; resets : int64> {
    var p : AlParser
    al_open(p, src)
    let g = int(BisonCount.stack_grows)
    let r = int(BisonCount.room_resets)
    if (positions) {
        var inscope ctx <- make_gz2_calc_stacks(reserve)
        gz2_calc_with(p, ctx)
        return (grows = ctx.counts[g], resets = ctx.counts[r])
    }
    var inscope ctx <- make_al_counted_stacks(reserve)
    al_counted_with(p, ctx)
    return (grows = ctx.counts[g], resets = ctx.counts[r])
}

[test(description = "the shared guard's cold path is entered once per growth event and the room is set again after it: on a parse 60 parentheses deep on a fresh context reserved to one, two and three entries, with positions and without, the cold path's entries and the stack grows are pinned")]
def test_room_reset_after_grow(t : T?) {
    let src = repeat("(", 60) + "1 ? 2 # 3 + 4" + repeat(")", 60)
    let plain = repeat("(", 60) + "1 + 2 * 3" + repeat(")", 60)
    // entries = the growth events: each grows the room's stacks to their next doubling, once per doubling
    // from the reserve to the parse's depth - 5 from one entry, 6 from two and from three; grows count each
    // stack grown - the shift's, the read-time ones and the int value stacks - per event
    for (reserve, entries, grows, bare_grows in [1, 2, 3], [5l, 6l, 6l], [37l, 42l, 42l], [21l, 24l, 24l]) {
        let pos = gz_growth(src, reserve, true)
        let bare = gz_growth(plain, reserve, false)
        t |> equal(pos.resets, entries, "reserve {reserve}, positions: cold-path entries")
        t |> equal(pos.grows, grows, "reserve {reserve}, positions: grows")
        t |> equal(bare.resets, entries, "reserve {reserve}, no positions: cold-path entries")
        t |> equal(bare.grows, bare_grows, "reserve {reserve}, no positions: grows")
    }
}

//! a right-recursive list: its reduces run after the end of input is read, so a parse keeps as many
//! read-time states as the list is long
[bison(tokens = AlTok, lexer = al_scan, counters = true)]
def rk_sum(var p : AlParser) : int {
    rule("l", "NUM l") <| $(n : AlToken; s : int) => n.value + s
    rule("l", "NUM") <| $(n : AlToken) => n.value
}

[test(description = "the read-time states a reduce chain keeps are written in slots the room holds: a right-recursive list of 300 numbers on a context reserved to one entry keeps 300 states after its one read of the end of input, and the parse gives the sum")]
def test_keep_in_room(t : T?) {
    var p : AlParser
    al_open(p, repeat("1 ", 299) + "2")
    var inscope ctx <- make_rk_sum_stacks(1)
    t |> equal(rk_sum_with(p, ctx), 301)
    t |> success(!p.failed, p.err)
    t |> equal(ctx.counts[int(BisonCount.saved_writes)], 300l)
}

var private tn_inner : AlParser

//! a grammar whose token action runs a nested parse of `p.nested` before it reads its token's field
[bison(tokens = AlTok, lexer = al_scan)]
def tn_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM '@'") <| $(n : AlToken) : int {
        let inner = tn_nested(p.nested)
        return n.value * 100 + inner
    }
    rule("t", "NUM") <| $(n : AlToken) => n.value
}

//! a grammar whose token action writes a field of the token it does not declare `var`
[bison(tokens = AlTok, lexer = al_scan)]
def tw_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM") <| $(n : AlToken) : int {
        n.value += 1000
        return n.value
    }
}

[test(description = "an action that writes a field of a token it does not declare `var` compiles and changes its own copy: 1 + 2 gives 1001 + 1002, as when every token was moved out")]
def test_token_written_by_action(t : T?) {
    var p : AlParser
    al_open(p, "1 + 2")
    t |> equal(tw_calc(p), 2003)
    t |> success(!p.failed, p.err)
}

//! a grammar whose action writes an int value argument passed in its slot and returns another value
[bison(tokens = AlTok, lexer = al_scan)]
def vw_calc(var p : AlParser) : int {
    rule("e", "e '+' u") <| $(a, b : int) => a + b
    rule("e", "u")
    rule("u", "'(' w ')'") <| $(x : int) : int {
        x = 99
        return x + 1
    }
    rule("w", "NUM") <| $(n : AlToken) => n.value
}

[test(description = "an int value passed in its slot reaches the action as a copy: the action of u: '(' w ')' writes 99 into its argument and returns 100 each time, so (1) + (5) gives 200, and the slot of the second w's value keeps the 5 it held")]
def test_value_in_place_is_a_copy(t : T?) {
    var inscope ctx <- make_vw_calc_stacks(4)
    var p : AlParser
    al_open(p, "(1) + (5)")
    t |> equal(vw_calc_with(p, ctx), 200)
    t |> success(!p.failed, p.err)
    t |> equal(ctx.bison`v`2[4], 5, "the slot of the second w's value after the parse (slot 0 is the start state's): {ctx.bison`v`2}")
}

//! an operator on ints that writes its left operand, which an action applies to a token's field
def operator ^^(var a : int&; b : int) : int {
    a = 7
    return b
}

//! a grammar whose token action hands a field to the writing operator `^^`
[bison(tokens = AlTok, lexer = al_scan)]
def wo_calc(var p : AlParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM") <| $(n : AlToken) => n.value ^^ 1
}

[test(description = "an action that hands a token's field to a user operator taking it `var` compiles and gives main's value: 1 + 2 + 3 with each field written by `^^` and 1 returned gives 3")]
def test_token_field_to_writing_operator(t : T?) {
    var p : AlParser
    al_open(p, "1 + 2 + 3")
    t |> equal(wo_calc(p), 3)
    t |> success(!p.failed, p.err)
}

//! `src` parsed by `tn_calc` from inside its own action
def tn_nested(src : string) : int {
    al_open(tn_inner, src)
    tn_inner.nested = ""
    return tn_calc(tn_inner)
}

[test(description = "a token is moved out of its slot in every shape of the action's body: a move out of a field, a `return <-`, a clone into a field, a reference binding, a lambda capture, a field handed to a `var` parameter, a field under `typeinfo`, a `?:` branch and a field interpolated into a string")]
def test_token_moved_in_every_shape(t : T?) {
    let unit = "$(n : FlexToken) => 1"
    for (body, moved in ["$(n : FlexToken) : int \{\n        var s <- n.text\n        return length(s) + n.col\n    \}",
                 "$(n : FlexToken) : int \{\n        return <- n.len\n    \}",
                 "$(n : FlexToken) : int \{\n        n.text := \"x\"\n        return n.col\n    \}",
                 "$(n : FlexToken) : int \{\n        var r & = unsafe(n.len)\n        return r\n    \}",
                 "$(n : FlexToken) : int \{\n        let f = @() : int => n.col\n        return invoke(f)\n    \}",
                 "$(n : FlexToken) : int \{\n        let s = \"z\{n.col\}\"\n        return length(s)\n    \}",
                 "$(n : FlexToken) : int \{\n        swap(n.len, n.col)\n        return n.len\n    \}",
                 "$(n : FlexToken) => int(typeinfo sizeof(n.len)) + n.col",
                 "$(n : FlexToken) => n.len > 1 ? 2 : n.col"],
                        [1, 1, 1, 1, 1, 1, 1, 1, 1]) {
        let src = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| {unit}", "rule(\"t\", \"NUM\") <| {body}")
        t |> success(src != dispatch_module(2), body)
        var text = ""
        let issues = compiled_body("token_row.das", src, "uf`bison`red`3") $(b) {
            text = describe(b)
        }
        t |> equal(issues, "", body)
        t |> equal(count(text, "<- bison`s.bison`toks["), moved, "{body}: {text}")
    }
}

[test(description = "an action's parameter for a token is writable, as the action declared it or not, so an operator or property taking it `var` resolves as it does for a moved token")]
def test_token_parameter_writable(t : T?) {
    let unit = "$(n : FlexToken) => 1"
    let read = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| {unit}", "rule(\"t\", \"NUM\") <| $(n : FlexToken) => n.len")
    let written = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| {unit}", "rule(\"t\", \"NUM\") <| $(n : FlexToken) : int \{\n        n.len = 3\n        return n.len\n    \}")
    t |> success(read != dispatch_module(2) && written != dispatch_module(2))
    let in_place = compiled_arg_types("arg_read.das", read, "uf`bison`act`3")
    let moved = compiled_arg_types("arg_written.das", written, "uf`bison`act`3")
    t |> success(find(in_place, "FlexToken") >= 0 && find(in_place, "FlexToken const") < 0, in_place)
    t |> success(find(moved, "FlexToken") >= 0 && find(moved, "FlexToken const") < 0, moved)
}

[test(description = "a nested parse from an action, which runs on a fresh context while the outer parse holds its own, leaves the outer parse's slots alone: the action of 3@ and 4@ reads its token after a nested parse of 5 + 6, and the sum is 300 + 11 + 400 + 11")]
def test_nested_parse_leaves_outer_slots(t : T?) {
    var p : AlParser
    al_open(p, "3@ + 4@")
    p.nested = "5 + 6"
    t |> equal(tn_calc(p), 722)
    t |> success(!p.failed, p.err)
}

[test(description = "a reduce moves every token its action names out of its slot into a local, the action's writable parameter, whatever the body does with it - a field read, a write, a `var` token - so the action sees main's token and no write reaches the token stack")]
def test_token_moved_out(t : T?) {
    let named = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| $(n : FlexToken) => 1", "rule(\"t\", \"NUM\") <| $(n : FlexToken) => n.len")
    let mutable = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| $(n : FlexToken) => 1", "rule(\"t\", \"NUM\") <| $(var n : FlexToken) : int \{\n        n.len++\n        return n.len\n    \}")
    let written = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| $(n : FlexToken) => 1", "rule(\"t\", \"NUM\") <| $(n : FlexToken) : int \{\n        n.len += 1000\n        return n.len\n    \}")
    let read2 = replace(dispatch_module(2), "rule(\"t\", \"NUM\") <| $(n : FlexToken) => 1", "rule(\"t\", \"NUM\") <| $(n : FlexToken) => n.len * 2 + n.col")
    t |> success(named != dispatch_module(2) && mutable != dispatch_module(2) && written != dispatch_module(2) && read2 != dispatch_module(2))
    for (src, moved in [named, mutable, written, read2], [1, 1, 1, 1]) {
        var text = ""
        let issues = compiled_body("token.das", src, "uf`bison`red`3") $(body) {
            text = describe(body)
        }
        t |> equal(issues, "")
        t |> equal(count(text, "<- bison`s.bison`toks["), moved, text)
        t |> equal(count(text, "bison`s.bison`toks[bison`depth]"), 1, text)
    }
}

//! a token of 12 bytes, so the position stack (16 bytes an entry) is the shift's widest
struct RpTok {
    kind : int
    line : int
    col : int
}

//! a lexer over a pre-made kind array
struct RpLexer {
    kinds : array<int>
    pos : int
    line : int
    col : int
    tok : RpTok
    failed : bool
    err : string
    file : string
}

struct RpParser : ParserStatus {
    lexer : RpLexer
}

def rp_scan(var lx : RpLexer) : bool {
    return false if (lx.pos >= length(lx.kinds))
    lx.tok = RpTok(kind = lx.kinds[lx.pos], line = 1, col = lx.pos + 1)
    lx.pos++
    return true
}

[unused_argument(p, r, expected)]
def rp_hook(p : RpParser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer => BisonAnswer()

[bison(tokens = AlTok, lexer = rp_scan, positions = true, on_error = rp_hook)]
def rp_calc(var p : RpParser) : int {
    rule("e", "e '+' t") <| $(a, b : int) => a + b
    rule("e", "t")
    rule("t", "NUM") <| $(n : RpTok) => 1
    rule("t", "'(' e ')'")
}

//! a parse of `depth` parentheses around one number on `ctx`, under a heap limit of `limit` bytes per
//! unreserved array (0: the limit as it is); a panic is recovered and the context released
def private rp_run(var ctx : rp_calc`Stacks; depth : int; limit : uint64) : string {
    var p : RpParser
    let src = repeat("(", depth) + "1" + repeat(")", depth)
    p.lexer.kinds |> reserve(length(src))
    for (c in src) {
        p.lexer.kinds |> push(is_number(c) ? int(AlTok.NUM) : c)
    }
    let keep = max_unreserved_size()
    var res = ""
    try {
        set_max_unreserved_size(limit) if (limit != 0ul)
        let v = rp_calc_with(p, ctx)
        set_max_unreserved_size(keep)
        res = p.failed ? "failed: {p.err}" : "ok {v}"
    } recover {
        set_max_unreserved_size(keep)
        release_rp_calc_stacks(ctx)
        res = "panic"
    }
    return res
}

[test(description = "a panic between two grows of the shared guard's cold path leaves the shift's stacks unequal, and the next parse on the released context is right: a heap limit that stops the position stack's grow (a 12-byte token) and one that stops the token stack's grow (a 16-byte token), each parse after release gives the value")]
def test_room_after_cut_grow(t : T?) {
    var inscope ctx <- make_rp_calc_stacks(0)
    t |> equal(rp_run(ctx, 300, 4000ul), "panic")
    t |> success(length(ctx.bison`at) < length(ctx.bison`states) && length(ctx.bison`toks) == length(ctx.bison`states),
                 "positions cut: {length(ctx.bison`states)} / {length(ctx.bison`toks)} / {length(ctx.bison`at)}")
    t |> equal(rp_run(ctx, 200, 0ul), "ok 1", "after the positions' cut")
    t |> equal(rp_run(ctx, 300, 0ul), "ok 1", "after the positions' cut, deeper")
    var inscope gctx <- make_gz2_calc_stacks(0)
    var p : AlParser
    al_open(p, repeat("(", 300) + "1" + repeat(")", 300))
    let keep = max_unreserved_size()
    var cut = false
    try {
        set_max_unreserved_size(4000ul)
        gz2_calc_with(p, gctx)
        set_max_unreserved_size(keep)
    } recover {
        set_max_unreserved_size(keep)
        release_gz2_calc_stacks(gctx)
        cut = true
    }
    t |> success(cut && length(gctx.bison`toks) < length(gctx.bison`states), "tokens cut: {cut} {length(gctx.bison`states)} / {length(gctx.bison`toks)} / {length(gctx.bison`at)}")
    al_open(p, repeat("(", 200) + "7" + repeat(")", 200))
    t |> equal(gz2_calc_with(p, gctx), 7, "after the tokens' cut")
    t |> success(!p.failed, p.err)
}

[test(description = "the shift's stacks grow under one guard from one reserved entry: a parse 60 parentheses deep with empty reduces after every number, a nested parse from an action, a reclassified and a substituted token, and positions kept, grows its stacks many times and gives the value of the same sum written flat")]
def test_stacks_grow_deep(t : T?) {
    var p : AlParser
    let body = "1 ? 2 # 3 + @ + 4"
    al_open(p, repeat("(", 60) + body + repeat(")", 60))
    p.nested = repeat("(", 30) + "5 + 6 ? 7" + repeat(")", 30)
    let before = gz_calc_counts()
    t |> equal(gz_calc(p), 28)
    t |> success(!p.failed, p.err)
    let after = gz_calc_counts()
    t |> success(after[int(BisonCount.stack_grows)] - before[int(BisonCount.stack_grows)] >= 15l, "{after[int(BisonCount.stack_grows)] - before[int(BisonCount.stack_grows)]} grows")
    al_open(p, "1 ? 2 # 3 + @ + 4")
    p.nested = "5 + 6 ? 7"
    t |> equal(gz_calc(p), 28)
    t |> success(!p.failed, p.err)
}

[test(description = "every function the generated code calls is public in bison_parser or bison_macro: a grammar using every annotation argument at once - an on_error hook, a refusing action, end_before, positions, reclassify, counters, counted, stack_reserve, state_items, a default-reduction mode - compiles in a module that requires bison_macro alone")]
def test_generated_calls_are_public(t : T?) {
    let none : array<VirtualFile>
    let hooks = "//! a hook that words nothing\n[unused_argument(p, r, expected)]\ndef hot_hook(p : HotParser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer \{\n    return BisonAnswer()\n\}\n\n//! the held token's kind unchanged\ndef hot_kind(p : HotParser) : int \{\n    return p.lexer.tok.kind\n\}\n\n"
    let args = "lexer = hot_scan, on_error = hot_hook, end_before = true, positions = true, reclassify = hot_kind, counters = true, counted = \"hot_twin\", stack_reserve = 4, state_items = \"hot_items\", default_reduction = \"consistent\")"
    let refusing = "rule(\"e\", \"NUM\") <| $(t : HotToken) : int \{\n        bison_refuse(p, \"zero\") if (t.value == 0)\n        return t.value\n    \}"
    let plain_num = "rule(\"e\", \"NUM\") <| $(t : HotToken) => t.value"
    var all = replace(replace(replace(replace(HOT_MODULE, "lexer = hot_scan)", args), "[bison(", "{hooks}[bison("),
                              plain_num, refusing), ", hot_path]", "]")
    all = replace(all, "[hot_path]\n", "")
    t |> success(find(all, "hot_twin") >= 0 && find(all, "bison_refuse") >= 0 && find(all, "hot_path") < 0)
    t |> equal(compile_issues("every_arg.das", all, none), "")
}

// values that own heap data on every path a parse leaves them: `own` takes its list and frees it,
// `peek` reads it without moving it, `drop` names none, `bad` builds one and refuses, `nest` parses
// `p.err` again from inside its action
[bison(tokens = CTok, lexer = calc_lex, counted = "ow_counted")]
def ow_calc(var p : Parser) : int {
    rule("s", "list '+'") <| $(var l : array<int>) : int {
        let v = length(l)
        delete l
        return v
    }
    rule("s", "list '*'") <| $(l : array<int>) => length(l) + 10
    rule("s", "list '/'") <| $() => 20
    rule("s", "list '-' bad") <| $() => 30
    rule("s", "'(' ')'") <| $() : int {
        var q : Parser
        parser_open(q, p.err, "calc.txt")
        let v = ow_calc(q)
        unsafe {
            delete q
        }
        return v + 100
    }
    rule("s", "'(' '(' ')'") <| $() : int {
        var q : Parser
        parser_open(q, p.err, "calc.txt")
        var inscope v <- ow_list(q)
        unsafe {
            delete q
        }
        return length(v) + 200
    }
    rule("bad", "NUM") <| $() : array<int> {
        bison_refuse(p, "bad", 1)
        return <- [7, 8, 9]
    }
    rule("list", "NUM") <| $() => [1, 2, 3, 4]
    rule("list", "list NUM") <| $(var l : array<int>; n : FlexToken) : array<int> {
        l |> push(n.kind)
        return <- l
    }
    root("s")
}

// a list returned by moving: `(` parses `p.err` again from inside its action, a nested parse whose
// result cannot be copied
[bison(tokens = CTok, lexer = calc_lex, end_before = true, on_error = lz_hook)]
def ow_list(var p : Parser) : array<int> {
    rule("list", "NUM") <| $() => [1, 2, 3, 4]
    rule("list", "'('") <| $() : array<int> {
        var q : Parser
        parser_open(q, p.err, "calc.txt")
        var inscope v <- ow_list(q)
        unsafe {
            delete q
        }
        return <- [length(v)]
    }
    rule("list", "list NUM") <| $(var l : array<int>; n : FlexToken) : array<int> {
        l |> push(n.kind)
        return <- l
    }
    root("list")
}

//! the live heap bytes `n` parses of `src` by `parse` leave, `nested` the source an action parses
//! again; each parser deleted after its parse
def ow_bytes(parse : function<(var p : Parser) : int>; src, nested : string; n : int) : uint64 {
    lz_mode = "takes"
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var q : Parser
        parser_open(q, src, "calc.txt")
        q.err = nested
        invoke(parse, q)
        unsafe {
            delete q
        }
    }
    return heap_bytes_allocated() - before
}

//! `ow_list` over `src` as an int: its length
def ow_list_len(var p : Parser) : int {
    var inscope l <- ow_list(p)
    return length(l)
}

[test(description = "a parse started inside an action runs on a fresh context that is freed when it returns: after a warm-up, the live heap after 20 outer parses with a nested parse is the heap after 10 - a copied result, a moved result, a nested parse that fails - and both are 0")]
def test_nested_parse_heap_flat(t : T?) {
    let cases <- [(@@ow_calc, "( )", "1 2 +"), (@@ow_list_len, "( 1", "1 2 3"), (@@ow_calc, "( )", "1 2 2"),
                  (@@ow_list_len, "(", "1 +")]
    for (c in cases) {
        ow_bytes(c._0, c._1, c._2, 3)
        let b10 = ow_bytes(c._0, c._1, c._2, 10)
        t |> equal(ow_bytes(c._0, c._1, c._2, 20), b10, c._2)
        t |> equal(b10, 0ul, c._2)
    }
}

[test(description = "owning values a parse leaves are finalized: after a warm-up, the live heap after 20 parses equals the heap after 10, and both are 0 - an accepted parse, a parse refused at the end of input and at a token the grammar does not take with lists on the stacks, a parse an action refuses (its built value not stored), a reduce whose action reads a list without moving it and one that names none - for the annotated function, its counted twin, and an end_before parser")]
def test_left_values_heap_flat(t : T?) {
    let inputs <- ["1 2 +", "1 2", "1 2 3 )", "1 - 4", "1 2 *", "1 /"]
    for (parse in [@@ow_calc, @@ow_counted, @@ow_list_len]) {
        for (src in inputs) {
            ow_bytes(parse, src, "", 3)
            let b10 = ow_bytes(parse, src, "", 10)
            t |> equal(ow_bytes(parse, src, "", 20), b10, src)
            t |> equal(b10, 0ul, src)
        }
    }
}

var private uv_made = 0
var private uv_fin = 0

//! a value whose finalizer counts the live values it finalizes; `delete` runs it and does not reset `id`
struct UvFin {
    data : array<int>
    id : int
}

def finalize(var f : UvFin) {
    if (f.id != 0) {
        uv_fin++
    }
    delete f.data
}

//! takes the refused token as `+`
[unused_argument(p, r, expected)]
def uv_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer => BisonAnswer(kind = '+')

// actions that take a finalized value and never name it, on every way a reduce or a parse can end: `+`
// accepts, `*` names it, `-` refuses from the action, `/` panics in the action, `1 1` is refused with the
// value on the stack
[bison(tokens = CTok, lexer = calc_lex, counted = "uv_counted")]
def uv_calc(var p : Parser) : int {
    rule("s", "f '+'") <| $(a : UvFin) => 1
    rule("s", "f '*'") <| $(a : UvFin) => a.id
    rule("s", "f '-'") <| $(a : UvFin) : int {
        bison_refuse(p, "refused")
        return 0
    }
    rule("s", "f '/'") <| $(a : UvFin) : int {
        if (uv_made > 0) {
            panic("boom")
        }
        return 0
    }
    rule("f", "NUM") <| $(n : FlexToken) : UvFin {
        uv_made++
        return <- UvFin(data = [1, 2], id = uv_made)
    }
}

// `uv_calc`'s rules with an on_error hook that takes a refused token as `+`
[bison(tokens = CTok, lexer = calc_lex, on_error = uv_hook)]
def uv_hooked(var p : Parser) : int {
    rule("s", "f '+'") <| $(a : UvFin) => 1
    rule("f", "NUM") <| $(n : FlexToken) : UvFin {
        uv_made++
        return <- UvFin(data = [1, 2], id = uv_made)
    }
}

//! the values made and finalized over `n` parses of `src` by `parse`, a panic recovered and the
//! context released
def uv_counts(parse : function<(var p : Parser) : int>; src : string; n : int) : int2 {
    let made = uv_made
    let fin = uv_fin
    for (_ in range(n)) {
        var p : Parser
        parser_open(p, src, "uv.txt")
        try {
            invoke(parse, p)
        } recover {
            uv_calc_release()
        }
        unsafe {
            delete p
        }
    }
    return int2(uv_made - made, uv_fin - fin)
}

[test(description = "a value an action takes and does not name is finalized exactly once: after a warm-up, 10 parses make 10 values and finalize 10 - accepted, refused by the action, panicking in the action, refused with the value on the stack (the next parse's write finalizes it), and recovered by an on_error hook that takes the refused token as `+`")]
def test_unnamed_value_finalized_once(t : T?) {
    for (src in ["1 +", "1 *", "1 -", "1 /", "1 1"]) {
        uv_counts(@@uv_calc, src, 3)
        t |> equal(uv_counts(@@uv_calc, src, 10), int2(10, 10), src)
    }
    uv_counts(@@uv_calc, "1 1", 1)
    uv_counts(@@uv_calc, "1 +", 1)
    t |> equal(uv_made - uv_fin, 0, "an accepted parse leaves no unnamed value live: it is finalized at its reduce, not at a later write over its slot")
    var q : Parser
    parser_open(q, "1 +", "uv.txt")
    let before = uv_counted_counts()
    t |> equal(uv_counted(q), 1)
    let after = uv_counted_counts()
    t |> equal(after[int(BisonCount.value_reads)] - before[int(BisonCount.value_reads)], 0l, "a value moved out only to be finalized is not a value read")
    t |> equal(after[int(BisonCount.token_reads)] - before[int(BisonCount.token_reads)], 0l, "an unnamed token is not read")
    uv_counts(@@uv_hooked, "1 1", 3)
    t |> equal(uv_counts(@@uv_hooked, "1 1", 10), int2(10, 10), "on_error")
}

[test(description = "a call the generated code makes to a helper of bison_parser or a builtin reaches it whatever the grammar's module defines: _helper_clash defines every one of the 22 helpers and length, empty, reserve and key_exists with signatures the calls match, and a struct BisonPos; its two grammars parse a finalized value and a struct without a finalize holding an array, refuse by default text, by an action, by a lexer error, by a flag set by hand and through an on_error hook, end before a token, run a nested parse and finalize every value exactly once, the module's own functions never called")]
def test_helpers_resolve_to_bison(t : T?) {
    let before = clash_counts()
    t |> equal(before.z, 0, "calls of the grammar module's own functions at its start, the reserved context made")
    let hooked = clash_hook_calls()
    var got <- [for (src in ["# 1 + 2", "# 1 +", "% 1 +", "% 1 + 2", "# 1 !", "# -", "# *", "# 1 + 2"]); clash_run(src)]
    got |> push_from <| [for (src in ["1 < 2", "1 < 2 < 3", "1 < <", "1 2"]); clash_hooked_run(src)]
    t |> equal(got, ["3", "0 0:0: unexpected end of input, expected one of: NUM, '-', '*'",
                     "0 0:0: unexpected end of input, expected one of: NUM, '-', '*'", "3", "0 bad byte", "0 1:3: minus",
                     "0 0:0: starred", "3", "1 | false", "1 | true", "0 1:5: unexpected '<', expected one of: NUM", "1 | true"])
    let after = clash_counts()
    t |> equal(after.x - before.x, 12, "values made, nested parses among them")
    t |> equal(after.y - before.y, 12, "values finalized")
    t |> equal(after.z - before.z, 0, "calls of the grammar module's own functions")
    t |> equal(clash_hook_calls() - hooked, 2, "the hook ran once and read a non-empty expected set")
}

//! a parser freed outside _container_clash, whose container finalizers would take its fields
def private cc_free_parser(var q : Parser) {
    unsafe {
        delete q
    }
}

//! one input of `test_container_values_freed_by_builtin`: `grammar` picks `cc_calc`, `cc_deep`,
//! `cc_rows` or `cc_struct`, `mend` takes a refused token as `;`, `nested` is the input of a nested
//! parse an `n` runs
struct CcCase {
    src : string
    mend : bool
    grammar : int
    nested : string
}

//! `c` parsed over a parser of its own, freed here
def private cc_run(c : CcCase) : string {
    cc_set_parser_free(@@cc_free_parser)
    var p : Parser
    let text = cc_parse(p, c.src, c.mend, c.grammar, c.nested)
    cc_free_parser(p)
    return text
}

//! the heap `n` more parses of `c` leave allocated after a first one
def private cc_heap_growth(c : CcCase; n : int) : int64 {
    cc_run(c)
    let h0 = heap_bytes_allocated()
    for (_ in range(n)) {
        cc_run(c)
    }
    return int64(heap_bytes_allocated()) - int64(h0)
}

//! the heap a parse of `c` and the contexts' release leave allocated, from released contexts
def private cc_release_growth(c : CcCase) : int64 {
    cc_release()
    let h0 = heap_bytes_allocated()
    cc_run(c)
    cc_release()
    return int64(heap_bytes_allocated()) - int64(h0)
}

//! the values `cc_struct` leaves to `delete`, as before the struct walk, counted per 10 parses
def private cc_check_deleted_as_before(t : T?) {
    // values the walk leaves to `delete`, as before it: `R` holds the module's struct, `U` an iterator -
    // the generated finalizer runs the module's finalize of each array once a value, which frees
    // nothing (2 calls a parse); `V` holds a lambda and `W` a raw pointer - not safe to delete, never
    // dropped; the heap each leaves grows the same per parse
    for (row in [("R ;", 20, 10), ("U ;", 20, 0), ("V ;", 0, 0), ("W ;", 0, 0)]) {
        let c = CcCase(src = row._0, grammar = 3)
        cc_run(c)
        let c0 = cc_counts()
        let h0 = heap_bytes_allocated()
        cc_run(c)
        let first = int64(heap_bytes_allocated()) - int64(h0)
        for (_ in range(9)) {
            cc_run(c)
        }
        let grown = int64(heap_bytes_allocated()) - int64(h0)
        let c1 = cc_counts()
        t |> equal(c1.x - c0.x, row._1, "calls of the module's container finalizers over 10 parses of '{row._0}', as delete makes them")
        t |> equal(c1.y - c0.y, row._2, "CcFin values made over 10 parses of '{row._0}'")
        t |> equal(c1.z - c0.z, row._2, "CcFin values finalized over 10 parses of '{row._0}': once each")
        t |> success(first > 0l, "a parse of '{row._0}' leaves heap the driver does not free")
        t |> equal(grown, 10l * first, "heap left by 10 parses of '{row._0}': the same each parse")
    }
}

[test(description = "a rule value is freed without any finalize the grammar's module defines for a builtin container, at any depth, and a value of the module's own type by the module's finalize once: _container_clash defines a finalize that frees nothing for array<int>, array<string> and table<int;int>; over an accept, a refusal with values on the stack, an on_error recovery, an action's refusal, an action's panic, named, moved-on and unnamed values, slot writes, a nested parse whose refused context is dropped with values on its stacks, containers as elements of an array and a table and as members of a tuple, a variant and a fixed array, and the module's struct inside an array and a tuple; structs without a finalize of their own holding an array, a table, a tuple, a variant or a fixed array of containers, such structs three levels deep, a string, a never-allocated array, such structs inside an array, a table, a tuple and a variant whose active member is the struct or an int, a field moved out and a struct cloned by an action; a string-keyed table, three levels of arrays, a table of tables, a tuple holding a table, a variant with its table, its int or nothing assigned, array<int>[2][3], moved-on and cloned arrays, a reserved-only and a large array, a table of the module's struct and a variant holding it - those are called 0 times, the heap stays flat, every value of the module's struct is finalized once but the ones a refusal leaves in their slots, a struct's @do_not_delete field keeps its buffer as the language's struct finalizer leaves it, a struct holding the module's struct or an iterator is deleted as before, 2 container finalizer calls a parse, and one holding a lambda or a raw pointer is never dropped")]
def test_container_values_freed_by_builtin(t : T?) {
    // `a - ;` refuses from an action before its `return <- x` runs, so the result it drops is an empty
    // default: only the count of the module's finalizer calls can see that drop, never the heap
    let cases = [CcCase(src = "a ;"), CcCase(src = "s ;"), CcCase(src = "t ;"), CcCase(src = "w ;"), CcCase(src = "a + + ;"),
                 CcCase(src = "s + ;"), CcCase(src = "t + ;"), CcCase(src = "w + ;"), CcCase(src = "a s t w !"),
                 CcCase(src = "a s t w #"), CcCase(src = "a s t w *"), CcCase(src = "a - ;"), CcCase(src = "a s t w"),
                 CcCase(src = "a + a", mend = true), CcCase(src = "n", nested = "a s t w"), CcCase(src = "n", nested = "a + a"),
                 CcCase(src = "n", nested = "a ;"), CcCase(src = "b ;", grammar = 1), CcCase(src = "m ;", grammar = 1),
                 CcCase(src = "u ;", grammar = 1), CcCase(src = "v ;", grammar = 1), CcCase(src = "d ;", grammar = 1),
                 CcCase(src = "e ;", grammar = 1), CcCase(src = "f ;", grammar = 1), CcCase(src = "b + ;", grammar = 1),
                 CcCase(src = "b m u v d e f !", grammar = 1), CcCase(src = "b m u v d e f", grammar = 1),
                 CcCase(src = "n", grammar = 1, nested = "b m u v d e f"), CcCase(src = "n", grammar = 1, nested = "b + +"),
                 CcCase(src = "a ;", grammar = 2), CcCase(src = "b ;", grammar = 2), CcCase(src = "c ;", grammar = 2),
                 CcCase(src = "d ;", grammar = 2), CcCase(src = "e ;", grammar = 2), CcCase(src = "f ;", grammar = 2),
                 CcCase(src = "g ;", grammar = 2), CcCase(src = "h ;", grammar = 2), CcCase(src = "i ;", grammar = 2),
                 CcCase(src = "j ;", grammar = 2), CcCase(src = "k ;", grammar = 2), CcCase(src = "l ;", grammar = 2),
                 CcCase(src = "m ;", grammar = 2), CcCase(src = "o ;", grammar = 2), CcCase(src = "i + + ;", grammar = 2),
                 CcCase(src = "j + + ;", grammar = 2), CcCase(src = "a b c d e f g h k l m o !", grammar = 2),
                 CcCase(src = "a b c d e f g h k l m o #", grammar = 2), CcCase(src = "a b c d e f g h k l m o *", grammar = 2),
                 CcCase(src = "a b c d e f g h k l m o", grammar = 2), CcCase(src = "a + a", mend = true, grammar = 2),
                 CcCase(src = "n", grammar = 2, nested = "a b c d e f g h k l m o"), CcCase(src = "A ;", grammar = 3),
                 CcCase(src = "B ;", grammar = 3), CcCase(src = "C ;", grammar = 3), CcCase(src = "D ;", grammar = 3),
                 CcCase(src = "E ;", grammar = 3), CcCase(src = "F ;", grammar = 3), CcCase(src = "G ;", grammar = 3),
                 CcCase(src = "I ;", grammar = 3), CcCase(src = "K ;", grammar = 3), CcCase(src = "L ;", grammar = 3),
                 CcCase(src = "M ;", grammar = 3), CcCase(src = "O ;", grammar = 3), CcCase(src = "A + + ;", grammar = 3),
                 CcCase(src = "F + ;", grammar = 3), CcCase(src = "L + ;", grammar = 3),
                 CcCase(src = "A B C D E F G I K L M O !", grammar = 3), CcCase(src = "A B C D E F G I K L M O #", grammar = 3),
                 CcCase(src = "A B C D E F G I K L M O *", grammar = 3), CcCase(src = "A B C D E F G I K L M O", grammar = 3),
                 CcCase(src = "A + A", mend = true, grammar = 3),
                 CcCase(src = "n", grammar = 3, nested = "A B C D E F G I K L M O"),
                 CcCase(src = "n", grammar = 3, nested = "A + +"), CcCase(src = "P ;", grammar = 3), CcCase(src = "Q ;", grammar = 3),
                 CcCase(src = "A x", grammar = 3), CcCase(src = "A y ;", grammar = 3), CcCase(src = "A + y x", grammar = 3)]
    let before = cc_counts()
    var got : array<string>
    var left : array<int>
    got |> reserve(length(cases))
    left |> reserve(length(cases))
    for (c in cases) {
        let at = cc_counts()
        got |> push(cc_run(c))
        t |> equal(cc_heap_growth(c, 10), 0l, "heap growth over 10 parses of '{c.src}' nested '{c.nested}'")
        t |> equal(cc_release_growth(c), 0l, "heap left by a parse of '{c.src}' nested '{c.nested}' and the contexts' release")
        let done = cc_counts()
        t |> equal(done.x - at.x, 0, "calls of the module's container finalizers over '{c.src}' nested '{c.nested}'")
        left |> push(done.y - before.y - (done.z - before.z))
    }
    t |> equal(left, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
                     3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
                     5, 5, 5, 5, 5, 5], "CcFin values made and not yet finalized after each input's 12 parses: the ones a refusal leaves in their slots")
    t |> equal(got, ["1", "1", "1", "1", "3", "2", "2", "2", "1", "panic", "0 1:1: refused", "0 1:1: minus",
                     "0 1:8: unexpected end of input, expected one of: '!', '#', '*', '+'", "2", "0", "0", "1", "1", "1", "1",
                     "1", "1", "1", "1", "2", "1", "0 1:14: unexpected end of input, expected one of: '!'", "0", "0", "1", "1",
                     "1", "1", "1", "1", "1", "1", "1", "1", "0", "1", "1", "1", "3", "3", "1", "panic", "0 1:1: refused",
                     "0 1:24: unexpected end of input, expected one of: '!', '#', '*'",
                     "0 1:5: unexpected 'a', expected one of: end of input", "0", "1", "1", "1", "1", "1", "1", "1", "1", "0",
                     "1", "1", "1", "3", "2", "2", "1", "panic", "0 1:1: refused",
                     "0 1:24: unexpected end of input, expected one of: '!', '#', '*'", "2", "0", "0", "1", "1", "1", "2", "3"], "each input's value and error text")
    // `H` holds a `@do_not_delete` array the struct's generated finalizer leaves alone: the drop leaves
    // it too, so each parse keeps that buffer, while the struct's other array is freed
    let kept = CcCase(src = "H ;", grammar = 3)
    let at = cc_counts()
    let one = cc_heap_growth(kept, 1)
    t |> success(one > 0l, "the @do_not_delete field's buffer stays allocated after a parse of 'H ;'")
    t |> equal(cc_heap_growth(kept, 10), 10l * one, "heap growth over 10 parses of 'H ;': the kept buffers only")
    t |> equal(cc_counts().x - at.x, 0, "calls of the module's container finalizers over 'H ;'")
    cc_check_deleted_as_before(t)
    let after = cc_counts()
    t |> success(after.y - before.y > 0, "CcFin values made")
}

[test(description = "a struct value whose finalize daslang's delete finds is deleted, so that finalize runs once per value, whatever its spelling: a defaulted second argument, another module, a typedef alias, a declaration after the grammar; one whose finalize delete does not find - a generic auto(TT), an option type, a private one in the struct's module - is walked, and its finalize runs 0 times, as delete runs it; the heap stays flat; a module that requires only bison_parser drops a struct value through bison_drop_value")]
def test_struct_finalize_lookup(t : T?) {
    for (row in [("d ;", 10), ("a ;", 10), ("f ;", 10), ("m ;", 10), ("g ;", 0), ("o ;", 0), ("r ;", 0)]) {
        let r = lk_run(row._0, 10)
        t |> equal(r.x, 10, "values made over 10 parses of '{row._0}'")
        t |> equal(r.y, row._1, "calls of the user finalize over 10 parses of '{row._0}', as daslang's delete makes them")
        t |> equal(r.z, 0, "heap left by 10 parses of '{row._0}'")
    }
    t |> equal(lk_parser_only_drop(), 0l, "heap left by a struct value dropped in a module that requires only bison_parser")
}

var pt_effects = 0

// `a: b` and `s: c` pass their value on through an action that returns its argument; `c: a`
// returns its argument after an effect
[bison(tokens = CTok, lexer = calc_lex, counted = "pt_counted")]
def pt_calc(var p : Parser) : int {
    rule("s", "s '+' c") <| $(l, r : int) : int => l + r
    rule("s", "c") <| $(x : int) => x
    rule("c", "a") <| $(x : int) : int {
        pt_effects++
        return x
    }
    rule("a", "b") <| $(x : int) => x
    rule("a", "'^'") <| $() => 1
    rule("b", "NUM") <| $(n : FlexToken) : int => 7
}

// `pt_calc` with its two pass-through rules written without an action
[bison(tokens = CTok, lexer = calc_lex, counted = "pt_free_counted")]
def pt_free(var p : Parser) : int {
    rule("s", "s '+' c") <| $(l, r : int) : int => l + r
    rule("s", "c")
    rule("c", "a") <| $(x : int) : int {
        pt_effects++
        return x
    }
    rule("a", "b")
    rule("a", "'^'") <| $() => 1
    rule("b", "NUM") <| $(n : FlexToken) : int => 7
}

// `fa: fb` passes a finalized value on through an action that moves its argument out
[bison(tokens = CTok, lexer = calc_lex, counted = "pf_counted")]
def pf_calc(var p : Parser) : int {
    rule("s", "s '+' fa") <| $(l : int; f : UvFin) => l + f.id
    rule("s", "fa") <| $(f : UvFin) => f.id
    rule("fa", "fb") <| $(f : UvFin) : UvFin {
        return <- f
    }
    rule("fb", "NUM") <| $(n : FlexToken) : UvFin {
        uv_made++
        return <- UvFin(data = [1, 2], id = uv_made)
    }
}

//! the counted twin's counts of one parse of `src`, the global context's growth excepted
def private pass_counts(parse : function<(var p : Parser) : int>; counts : function<() : BisonCounts>; src : string) : tuple<value : int; c : BisonCounts> {
    let before = invoke(counts)
    var p : Parser
    parser_open(p, src, "pt.txt")
    let v = invoke(parse, p)
    var c = invoke(counts)
    for (k in range(length(c))) {
        c[k] -= before[k]
    }
    return (value = v, c = c)
}

[test(description = "a unit production whose action only returns its argument reduces as an action-less one, moving no value: on 1 + 2 + 3, a: b and s: c run no action - 4 free units, 8 action calls, 7 value reads, 8 value writes - while c: a, whose action has an effect, runs 3 times; a finalized value passed on so is finalized exactly once")]
def test_pass_through_action_moves_nothing(t : T?) {
    pt_effects = 0
    let r = pass_counts(@@pt_counted, @@pt_counted_counts, "1 + 2 + 3")
    t |> equal(r.value, 21)
    t |> equal(pt_effects, 3, "the action with an effect runs on every reduce")
    t |> equal(r.c[int(BisonCount.free_units)], 4l)
    t |> equal(r.c[int(BisonCount.action_calls)], 8l)
    t |> equal(r.c[int(BisonCount.value_reads)], 7l)
    t |> equal(r.c[int(BisonCount.value_writes)], 8l)
    let made = uv_made
    let fin = uv_fin
    let f = pass_counts(@@pf_counted, @@pf_counted_counts, "1 + 2 + 3")
    t |> equal(f.value, made * 3 + 6)
    t |> equal(f.c[int(BisonCount.free_units)], 3l)
    t |> equal(f.c[int(BisonCount.action_calls)], 6l)
    t |> equal(uv_made - made, 3)
    t |> equal(uv_fin - fin, 3, "finalized once each")
    var q : Parser
    parser_open(q, "1 + 2 + 3", "pt.txt")
    t |> equal(pt_calc(q), 21)
}

[test(description = "an action that returns its argument of another type than the value it takes is called, as any action: an int argument of a unit production whose right-hand side yields a string fails the compile at the rule's line with the call's error")]
def test_pass_through_action_type_checked(t : T?) {
    let body = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n    rule(\"e\", \"s\") <| $(x : int) => x\n"
        + "    rule(\"s\", \"NUM\") <| $(n : FlexToken) => \"s\"\n")
    let issues = compile_issues("passtype.das", grammar_module(body))
    t |> has_issue(issues, "invalid argument 'x' (1). expecting 'int")
    t |> has_issue(issues, "passtype.das:16:")
}

typedef PtInt = int

// `a: b` names the value's type through a typedef
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_alias_counted")]
def pc_alias(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : PtInt) : PtInt => x
    rule("b", "NUM") <| $(n : FlexToken) : int => 7
}

// `a: b` passes on a value whose rule leaves its type to inference
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_inferred_counted")]
def pc_inferred(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : int) : int => x
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

// `a: b` declares a const result for its int argument
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_const_counted")]
def pc_const(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : int) : int const => x
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

// `a: b` declares the argument's own type as its result
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_same_counted")]
def pc_same(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : int) : int => x
    rule("b", "NUM") <| $(n : FlexToken) : int => 7
}

var pc_global = 9

// `a: b` returns a global of the argument's type, not the argument
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_other_counted")]
def pc_other(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : int) => pc_global
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

// `a: b` returns its argument and has a finally block with an effect
[bison(tokens = CTok, lexer = calc_lex, counted = "pc_finally_counted")]
def pc_finally(var p : Parser) : int {
    rule("s", "a") <| $(x : int) => x + 1
    rule("a", "b") <| $(x : int) : int {
        return x
    } finally {
        pt_effects++
    }
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

[test(description = "a ladder whose unit rules pass their value on through actions that return their argument runs as the same ladder written without them: on an accepted, a refused and an incomplete input, the same value and error, the same count of every counter, and contexts of one size")]
def test_pass_through_as_actionless(t : T?) {
    pass_counts(@@pt_counted, @@pt_counted_counts, "1 + 2 + 3")
    pass_counts(@@pt_free_counted, @@pt_free_counted_counts, "1 + 2 + 3")
    for (src in ["1 + 2 + 3", "1 1", "1 +"]) {
        let with_actions = pass_counts(@@pt_counted, @@pt_counted_counts, src)
        let without = pass_counts(@@pt_free_counted, @@pt_free_counted_counts, src)
        t |> equal(with_actions.value, without.value, src)
        for (k in range(length(without.c))) {
            t |> equal(with_actions.c[k], without.c[k], "{src}: counter {k}")
        }
    }
    t |> equal(typeinfo sizeof(make_pt_calc_stacks(0)), typeinfo sizeof(make_pt_free_stacks(0)))
}

[test(description = "an action is a pass-through only when the argument, its result and the value it takes are one type as written: a typedef, a value whose rule leaves its type to inference, a const result, a global returned in the argument's place and a finally block keep the action called, with the value the call gives; a declared result of the argument's own type over a value declared the same is a pass-through")]
def test_pass_through_needs_no_conversion(t : T?) {
    let rows <- [
        (name = "const result", parse = @@pc_const_counted, counts = @@pc_const_counted_counts, value = 8, free = 0l),
        (name = "same type", parse = @@pc_same_counted, counts = @@pc_same_counted_counts, value = 8, free = 1l),
        (name = "another name", parse = @@pc_other_counted, counts = @@pc_other_counted_counts, value = 10, free = 0l),
        (name = "finally", parse = @@pc_finally_counted, counts = @@pc_finally_counted_counts, value = 8, free = 0l),
        (name = "typedef", parse = @@pc_alias_counted, counts = @@pc_alias_counted_counts, value = 8, free = 0l),
        (name = "inferred value", parse = @@pc_inferred_counted, counts = @@pc_inferred_counted_counts, value = 8, free = 0l)]
    pt_effects = 0
    for (row in rows) {
        let r = pass_counts(row.parse, row.counts, "1")
        t |> equal(r.value, row.value, row.name)
        t |> equal(r.c[int(BisonCount.free_units)], row.free, row.name)
    }
    t |> equal(pt_effects, 1, "the finally block ran")
}

//! a module whose unit rule `a: d` takes the derived class `VD?` that `d` gives, where `a` holds the
//! base class `VB?` through `a: NUM NUM`; `ACTION` is the unit rule's action; it parses `1` at its start
//! and panics unless the value is 7
let private CONVERT_MODULE = "options gen2\nrequire flex/flex_macro\nrequire bison/bison_macro\n\nenum Tok \{\n    NUM = 256\n\}\n\nstruct VB \{\n    v : int\n\}\n\nstruct VD : VB \{\n    w : int\n\}\n\n[flex]\ndef lx(var lx : FlexLexer) : bool \{\n    rule(\"[0-9]+\") \{\n        lx |> emit(256)\n    \}\n\}\n\n[bison(tokens = Tok, lexer = lx)]\ndef calc(var p : Parser) : int \{\n    rule(\"s\", \"a\") <| $(x : VB?) => x.v\n    rule(\"d\", \"NUM\") <| $(n : FlexToken) : VD? => new VD(v = 7, w = 1)\n    rule(\"a\", \"d\") <| ACTION\n    rule(\"a\", \"NUM NUM\") <| $(n, m : FlexToken) : VB? => new VB(v = 5)\n\}\n\ndef parsed() : int \{\n    var p : Parser\n    parser_open(p, \"1\", \"\")\n    let v = calc(p)\n    if (p.failed || v != 7) \{\n        panic(\"\{v\} \{p.err\}\")\n    \}\n    return v\n\}\n\nlet g_v = parsed()\n"

[test(description = "a unit action that converts its value - an upcast on the result, an argument declared as the base class with a result or without - is called, as on a grammar without pass-through: the module compiles, starts and parses 1 to 7, the base-class rule's other production writing the base type")]
def test_pass_through_conversions_called(t : T?) {
    let none : array<VirtualFile>
    for (action in ["$(x : VD?) : VB? => x", "$(x : VB?) : VB? => x", "$(x : VB?) => x"]) {
        t |> equal(start_issues("convert.das", replace(CONVERT_MODULE, "ACTION", action), none), "", action)
    }
}

[test(description = "a unit action whose rule's first action declares another type is called, as any action: the compile fails with the type gate's message at the rule's line and no other error")]
def test_pass_through_lhs_type_kept(t : T?) {
    let body = ("    rule(\"e\", \"a\") <| $(x : float) => int(x)\n    rule(\"a\", \"'x'\") <| $() : float => 1.0\n"
        + "    rule(\"a\", \"b\") <| $(x : int) : int => x\n    rule(\"b\", \"NUM\") <| $(n : FlexToken) : int => 2\n")
    let issues = compile_issues("passlhs.das", grammar_module(body))
    t |> has_issue(issues, "rule(\"a\", \"b\"): the action returns another type than the one of rule(\"a\", \"'x'\")")
    t |> equal(count(issues, "error["), 1, issues)
}

[test(description = "a reference argument is never a pass-through: a unit action that takes its value by reference and returns it fails the compile at the rule's line, as when the action is called")]
def test_pass_through_reference_refused(t : T?) {
    let body = ("    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n    rule(\"e\", \"s\") <| $(x : int&) => x\n"
        + "    rule(\"s\", \"NUM\") <| $(n : FlexToken) => 2\n")
    let issues = compile_issues("passref.das", grammar_module(body))
    t |> has_issue(issues, "passref.das:16:")
}

// unnamed values of every owning kind: a tuple, a variant, a table and a string
[bison(tokens = CTok, lexer = calc_lex)]
def uk_calc(var p : Parser) : int {
    rule("s", "'(' tu") <| $(x : tuple<a : array<int>; b : string>) => 1
    rule("s", "'^' va") <| $(x : variant<a : array<int>; b : int>) => 2
    rule("s", "'<' ta") <| $(x : table<string; int>) => 3
    rule("s", "'+' st") <| $(x : string) => 4
    rule("s", "'-' tu") <| $(x : tuple<a : array<int>; b : string>) : int {
        bison_refuse(p, "no")
        return 0
    }
    rule("tu", "NUM") <| $(n : FlexToken) : tuple<a : array<int>; b : string> {
        return <- (a = [1, 2, 3, 4, 5, 6, 7, 8], b = "x{n.kind}")
    }
    rule("va", "NUM") <| $(n : FlexToken) : variant<a : array<int>; b : int> {
        return <- variant<a : array<int>; b : int>(a <- [1, 2, 3, 4, 5, 6, 7, 8])
    }
    rule("ta", "NUM") <| $(n : FlexToken) : table<string; int> {
        return <- { "a" => 1, "b" => 2 }
    }
    rule("st", "NUM") <| $(n : FlexToken) => "s{n.kind}"
}

//! the live heap bytes `n` parses of `src` by `uk_calc` leave
def uk_bytes(src : string; n : int) : uint64 {
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var p : Parser
        parser_open(p, src, "uk.txt")
        uk_calc(p)
        unsafe {
            delete p
        }
    }
    return heap_bytes_allocated() - before
}

[test(description = "unnamed values of every owning kind leave the heap flat: after a warm-up, 20 parses leave what 10 leave, 0 - a tuple, a variant, a table and a string taken and not named, accepted, refused by the action, and refused with the value on the stack")]
def test_unnamed_values_heap_flat(t : T?) {
    for (src in ["( 1", "^ 1", "< 1", "+ 1", "- 1", "( 1 1"]) {
        uk_bytes(src, 3)
        let b10 = uk_bytes(src, 10)
        t |> equal(uk_bytes(src, 20), b10, src)
        t |> equal(b10, 0ul, src)
    }
}

[test(description = "an action argument's declared type is checked whether or not the body names it: a string declared for an int value fails the compile at the rule's line with the mismatched argument, named and unnamed")]
def test_unnamed_argument_type_checked(t : T?) {
    let head = "    rule(\"e\", \"NUM\") <| $(n : FlexToken) => 1\n"
    let shapes <- [
        (action = "$(a : string; n : FlexToken) => 2", text = "argument 'a' is declared string, the value it takes is of another type"),
        (action = "$(a : string; n : FlexToken) => length(a)", text = "invalid argument 'a' (1). expecting 'string"),
        (action = "$(a : int const&; n : FlexToken) => 2", text = "argument 'a' is declared a reference")]
    for (shape in shapes) {
        let issues = compile_issues("argtype.das", grammar_module(head + "    rule(\"e\", \"e NUM\") <| {shape.action}\n"))
        t |> has_issue(issues, shape.text)
        t |> has_issue(issues, "argtype.das:16:")
    }
    let right = compile_issues("argtype2.das", grammar_module(head + "    rule(\"e\", \"e NUM\") <| $(a : int; n : FlexToken) => 2\n"))
    t |> equal(right, "")
}

enum FlTok {
    X = 256
    Y
    Z
}

// a lexer whose tokens come from three files, as a preprocessed C lexer's do: `x` from a.h, `y`
// from b.c, `z` from c.h; the lexer's `file` is the last token's
[flex]
def fl_lex(var lx : FlexLexer) : bool {
    rule("x") {
        lx.file = "a.h"
        lx |> emit(FlTok.X)
    }
    rule("y") {
        lx.file = "b.c"
        lx |> emit(FlTok.Y)
    }
    rule("z") {
        lx.file = "c.h"
        lx |> emit(FlTok.Z)
    }
    rule("[\\-+*/(]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ \\t\\r\\n]+") {
    }
}

// refusals at a symbol of another file than the lexer's last token: `+` at symbol 1, `-` at
// symbol 2, `(` at an empty rule, whose position is the held token's
[bison(tokens = FlTok, lexer = fl_lex)]
def fl_calc(var p : Parser) : int {
    rule("s", "X Y '+'") <| $() : int {
        bison_refuse(p, "bad first symbol", 1)
        return 1
    }
    rule("s", "X Y '-'") <| $() : int {
        bison_refuse(p, "bad second symbol", 2)
        return 2
    }
    rule("s", "X Y '*'") <| $() : int {
        bison_refuse(p, "bad production")
        return 3
    }
    rule("s", "'(' e Y") <| $() => 4
    rule("e", "") <| $() : int {
        bison_refuse(p, "bad empty")
        return 0
    }
    root("s")
}

// an empty rule reduced on a held token: every reduce reads its lookahead
[bison(tokens = FlTok, lexer = fl_lex, default_reduction = "accepting")]
def fl_held(var p : Parser) : int {
    rule("s", "'(' e Y") <| $() => 4
    rule("e", "") <| $() : int {
        bison_refuse(p, "bad empty")
        return 0
    }
    root("s")
}

//! the hook's record: the file and position of the two symbols below the refused token
[unused_argument(p, expected)]
def fl_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let a = bison_position_at(r, 0)
    let b = bison_position_at(r, 1)
    return BisonAnswer(text = "{bison_file_at(r, 1)}:{b.x}:{b.y} {bison_file_at(r, 0)}:{a.x}:{a.y}")
}

// `fl_calc`'s symbols with an `on_error` hook that names their files, every reduce reading its
// lookahead so the refused token is read above both
[bison(tokens = FlTok, lexer = fl_lex, on_error = fl_hook, positions = true, default_reduction = "accepting")]
def fl_hooked(var p : Parser) : int {
    rule("s", "X Y") <| $() => 1
    root("s")
}

//! the value or error of `parse` over `src`, read as `start.c`
def fl_run(parse : function<(var p : Parser) : int>; src : string) : string {
    var p : Parser
    parser_open(p, src, "start.c")
    let v = invoke(parse, p)
    let out = p.failed ? p.err : "{v}"
    unsafe {
        delete p
    }
    return out
}

[test(description = "a refusal's file:line:col names the file of the symbol it is at, not the lexer's last file: x at a.h:10:2 and y at b.c:20:3, refused at symbol 1 gives a.h:10:2 and at symbol 2 b.c:20:3, the production's own position a.h:10:2; an empty rule takes the held token's file and position, or with no token held the lexer's; a default message names the refused token's file; the on_error hook's record carries each read-time position's file; a warm parse with positions on allocates no heap block and no string, the file a pointer copied per shift")]
def test_refusal_file_of_symbol(t : T?) {
    let lead = repeat("\n", 9) + " x" + repeat("\n", 10) + "  y "
    t |> equal(fl_run(@@fl_calc, lead + "+"), "a.h:10:2: bad first symbol")
    t |> equal(fl_run(@@fl_calc, lead + "-"), "b.c:20:3: bad second symbol")
    t |> equal(fl_run(@@fl_calc, lead + "*"), "a.h:10:2: bad production")
    t |> equal(fl_run(@@fl_calc, "(" + repeat("\n", 4) + "   y"), "start.c:1:2: bad empty")
    t |> equal(fl_run(@@fl_held, "(" + repeat("\n", 4) + "   y"), "b.c:5:4: bad empty")
    t |> equal(fl_run(@@fl_calc, lead + "z"), "c.h:20:5: unexpected token kind 258, expected one of: '+', '-', '*'")
    t |> equal(fl_run(@@fl_hooked, lead + "z"), "c.h:20:5: a.h:10:2 b.c:20:3")
    var p : Parser
    parser_open(p, lead, "start.c")
    t |> equal(fl_hooked(p), 1)
    for (_ in range(2)) {
        parser_open(p, lead, "start.c")
        let blocks = heap_allocation_count()
        let strings = string_heap_allocation_count()
        t |> equal(fl_hooked(p), 1)
        t |> equal(heap_allocation_count() - blocks, 0ul)
        t |> equal(string_heap_allocation_count() - strings, 0ul)
    }
    unsafe {
        delete p
    }
}

struct PvNode {
    v : int
}

struct PvHolder {
    kids : array<int>
    n : PvNode?
}

struct PvCb {
    xs : array<int>
    f : lambda<() : int>
}

variant PvVar {
    list : array<int>
    node : PvNode?
}

variant PvPlain {
    list : array<int>
    name : string
}

class PvCls {
    v : int
}

// every node the pointer-valued grammars make, with the value each was made with
var pv_nodes : array<PvNode?>
var pv_want : array<int>

//! a node the test owns: registered, freed only by `pv_check_and_free`
def pv_node(v : int) : PvNode? {
    var n = new PvNode(v = v)
    pv_nodes |> push(n)
    pv_want |> push(v)
    return n
}

//! the count of registered nodes whose value is still the one they were made with; then every node
//! freed by the test - a node the driver had freed is a second free here
def pv_check_and_free() : int {
    var intact = 0
    for (n, w in pv_nodes, pv_want) {
        intact += n.v == w ? 1 : 0
    }
    unsafe {
        delete pv_nodes
    }
    pv_want |> clear()
    return intact
}

// a list of nodes the test owns: the left-recursive action copies the list (`:=`) and does not
// move it, so the list it read and the one it returns share every node; `'-' bad` refuses with
// lists on the stack, `'+'` reads the list
[bison(tokens = CTok, lexer = calc_lex)]
def pv_list(var p : Parser) : int {
    rule("s", "list '+'") <| $(l : array<PvNode?>) : int {
        var t = 0
        for (n in l) {
            t += n.v
        }
        return t
    }
    rule("s", "list '-' bad") <| $() => 30
    rule("bad", "NUM") <| $() : array<PvNode?> {
        bison_refuse(p, "bad", 1)
        return <- [pv_node(9)]
    }
    rule("list", "NUM") <| $() : array<PvNode?> {
        return <- [pv_node(1)]
    }
    rule("list", "list NUM") <| $(l : array<PvNode?>; n : FlexToken) : array<PvNode?> {
        var out := l
        out |> push(pv_node(length(l) + 1))
        return <- out
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_table(var p : Parser) : int {
    rule("s", "l") <| $(l : table<int; PvNode?>) => length(l)
    rule("l", "NUM") <| $() : table<int; PvNode?> {
        return <- {1 => pv_node(1)}
    }
    rule("l", "l NUM") <| $(var l : table<int; PvNode?>; n : FlexToken) : table<int; PvNode?> {
        l[length(l) + 1] = pv_node(2)
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_tuple(var p : Parser) : int {
    rule("s", "l") <| $(l : tuple<array<int>; PvNode?>) => length(l._0) * 10 + l._1.v
    rule("l", "NUM") <| $() : tuple<array<int>; PvNode?> {
        return <- (array<int>(1), pv_node(1))
    }
    rule("l", "l NUM") <| $(var l : tuple<array<int>; PvNode?>; n : FlexToken) : tuple<array<int>; PvNode?> {
        l._0 |> push(2)
        l._1 = pv_node(length(l._0))
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_nested(var p : Parser) : int {
    rule("s", "l") <| $(l : tuple<tuple<array<int>; PvNode?>; int>) => length(l._0._0) * 10 + l._0._1.v + l._1
    rule("l", "NUM") <| $() : tuple<tuple<array<int>; PvNode?>; int> {
        return <- ((array<int>(1), pv_node(1)), 100)
    }
    rule("l", "l NUM") <| $(var l : tuple<tuple<array<int>; PvNode?>; int>; n : FlexToken) : tuple<tuple<array<int>; PvNode?>; int> {
        l._0._0 |> push(2)
        l._0._1 = pv_node(length(l._0._0))
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_holder(var p : Parser) : int {
    rule("s", "l") <| $(l : PvHolder) => length(l.kids) * 10 + l.n.v
    rule("l", "NUM") <| $() : PvHolder {
        return <- PvHolder(n = pv_node(1))
    }
    rule("l", "l NUM") <| $(var l : PvHolder; n : FlexToken) : PvHolder {
        l.kids |> push(2)
        l.n = pv_node(length(l.kids))
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_lambda(var p : Parser) : int {
    rule("s", "l") <| $(l : PvCb) => length(l.xs) * 10 + invoke(l.f)
    rule("l", "NUM") <| $() : PvCb {
        return <- PvCb(f <- @() => 1)
    }
    rule("l", "l NUM") <| $(var l : PvCb; n : FlexToken) : PvCb {
        l.xs |> push(2)
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_variant(var p : Parser) : int {
    rule("s", "l") <| $(l : PvVar) => l is node ? (l as node).v : length(l as list)
    rule("l", "NUM") <| $() : PvVar {
        return <- PvVar(list = array<int>(1))
    }
    rule("l", "l NUM") <| $(var l : PvVar; n : FlexToken) : PvVar {
        return <- PvVar(node = pv_node(l is list ? 5 : (l as node).v + 1))
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_class(var p : Parser) : int {
    rule("s", "l") <| $(l : array<PvCls?>) : int {
        var t = 0
        for (c in l) {
            t += c.v
        }
        return t
    }
    rule("l", "NUM") <| $() : array<PvCls?> {
        return <- [new PvCls(v = 1)]
    }
    rule("l", "l NUM") <| $(var l : array<PvCls?>; n : FlexToken) : array<PvCls?> {
        l |> push(new PvCls(v = 2))
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_iter(var p : Parser) : int {
    rule("s", "l") <| $(var l : iterator<int>) : int {
        var t = 0
        for (x in l) {
            t += x
        }
        return t
    }
    rule("l", "NUM") <| $() : iterator<int> {
        return <- generator<int>() <| $() {    // nolint:STYLE002 - the generator body does not parse as a trailing block
            yield 1
            yield 2
            return false
        }
    }
    rule("l", "l NUM") <| $(var l : iterator<int>; n : FlexToken) : iterator<int> {
        return <- l
    }
    root("s")
}

[bison(tokens = CTok, lexer = calc_lex)]
def pv_plain(var p : Parser) : int {
    rule("s", "l") <| $(l : tuple<PvPlain; array<string>>) => (l._0 is list ? length(l._0 as list) : 50) + length(l._1)
    rule("l", "NUM") <| $() : tuple<PvPlain; array<string>> {
        return <- (PvPlain(list = array<int>(1, 2)), array<string>("a"))
    }
    rule("l", "l NUM") <| $(var l : tuple<PvPlain; array<string>>; n : FlexToken) : tuple<PvPlain; array<string>> {
        l._1 |> push("b")
        return <- l
    }
    root("s")
}

//! the value or error of `parse` over `src`
def pv_run(parse : function<(var p : Parser) : int>; src : string) : string {
    var p : Parser
    parser_open(p, src, "calc.txt")
    let v = invoke(parse, p)
    let out = p.failed ? p.err : "{v}"
    unsafe {
        delete p
    }
    return out
}

[test(description = "a grammar whose value type holds a raw pointer, a lambda or a class pointer compiles and parses - an array, a table, a tuple and a nested tuple of node pointers, a struct with an array and a node pointer, a struct with a lambda, a variant with a pointer, an array of class pointers - as do the finalized kinds: an iterator and a plain-data variant in a tuple")]
def test_pointer_values_compile(t : T?) {
    t |> equal(pv_run(@@pv_list, "1 2 3 +"), "6")
    t |> equal(pv_run(@@pv_table, "1 2 3"), "3")
    t |> equal(pv_run(@@pv_tuple, "1 2 3"), "33")
    t |> equal(pv_run(@@pv_nested, "1 2 3"), "133")
    t |> equal(pv_run(@@pv_holder, "1 2 3"), "22")
    t |> equal(pv_run(@@pv_lambda, "1 2 3"), "21")
    t |> equal(pv_run(@@pv_variant, "1 2 3"), "6")
    t |> equal(pv_run(@@pv_variant, "1"), "1")
    t |> equal(pv_run(@@pv_class, "1 2 3"), "5")
    t |> equal(pv_run(@@pv_iter, "1 2 3"), "3")
    t |> equal(pv_run(@@pv_plain, "1 2 3"), "5")
    t |> equal(pv_check_and_free(), 17)
}

[test(description = "the driver does not finalize a value that holds a raw pointer: after accepted parses whose action copies the list (:=) rather than moving it, parses refused at the end of input and by an action with lists on the stacks, an overwrite of those leftovers by the next parse, and pv_list_release(), every node keeps its value and the test frees each once")]
def test_pointer_values_not_finalized(t : T?) {
    t |> equal(pv_check_and_free(), 0)
    t |> equal(pv_run(@@pv_list, "1 2 3 +"), "6")
    t |> equal(pv_run(@@pv_list, "1 2 3"), "calc.txt:1:6: unexpected end of input, expected one of: '+', '-', NUM")
    t |> equal(pv_run(@@pv_list, "1 2 - 4"), "calc.txt:1:7: bad")
    t |> equal(pv_run(@@pv_list, "4 +"), "1")
    t |> equal(pv_run(@@pv_list, "1 2 3 4"), "calc.txt:1:8: unexpected end of input, expected one of: '+', '-', NUM")
    pv_list_release()
    t |> equal(pv_run(@@pv_list, "1 2 +"), "3")
    for (parse in [@@pv_table, @@pv_tuple, @@pv_nested, @@pv_holder, @@pv_variant]) {
        pv_run(parse, "1 2 3 +")
        pv_run(parse, "1 2")
    }
    let made = length(pv_nodes)
    t |> equal(pv_check_and_free(), made)
}

//! an answer placed at the symbol below the refused token's neighbour, naming that symbol's file
[unused_argument(p, expected)]
def fl_at_hook(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let b = bison_position_at(r, 1)
    return BisonAnswer(text = "bad here", line = b.x, col = b.y, file = bison_file_at(r, 1))
}

//! an answer placed at that symbol that names no file, as a hook written before `file` was
[unused_argument(p, expected)]
def fl_at_hook_no_file(p : Parser; r : BisonRefusal; expected : block<() : array<int>>) : BisonAnswer {
    let b = bison_position_at(r, 1)
    return BisonAnswer(text = "bad here", line = b.x, col = b.y)
}

[bison(tokens = FlTok, lexer = fl_lex, on_error = fl_at_hook, positions = true, default_reduction = "accepting")]
def fl_placed(var p : Parser) : int {
    rule("s", "X Y") <| $() => 1
    root("s")
}

[bison(tokens = FlTok, lexer = fl_lex, on_error = fl_at_hook_no_file, positions = true, default_reduction = "accepting")]
def fl_placed_no_file(var p : Parser) : int {
    rule("s", "X Y") <| $() => 1
    root("s")
}

[test(description = "an on_error hook that places its error at an earlier symbol names that symbol's file in the answer, and p.err carries it: x from a.h, y from b.c, refused z from c.h gives a.h at x's position; a hook that names no file keeps the lexer's file, as before the answer had one")]
def test_hook_answer_file(t : T?) {
    let lead = repeat("\n", 9) + " x" + repeat("\n", 10) + "  y "
    t |> equal(fl_run(@@fl_placed, lead + "z"), "a.h:10:2: bad here")
    t |> equal(fl_run(@@fl_placed_no_file, lead + "z"), "c.h:10:2: bad here")
}

// a list whose `^` panics and whose `(` parses `p.err` again from inside its action, a nested
// parse that may panic, deleting its own parser before it passes the panic on; `nk_sum` the same
// over a copyable value
[bison(tokens = CTok, lexer = calc_lex)]
def nk_list(var p : Parser) : array<int> {
    rule("list", "NUM") <| $() => [1, 2, 3, 4]
    rule("list", "'^'") <| $() : array<int> {
        panic("nested boom")
    }
    rule("list", "'('") <| $() : array<int> {
        var q : Parser
        parser_open(q, p.err, "calc.txt")
        var n = 0
        try {
            var inscope v <- nk_list(q)
            n = length(v)
        } recover {
            unsafe {
                delete q
            }
            bison_panic_again()
        }
        unsafe {
            delete q
        }
        return <- [n]
    }
    rule("list", "list NUM") <| $(var l : array<int>; n : FlexToken) : array<int> {
        l |> push(n.kind)
        return <- l
    }
    root("list")
}

[bison(tokens = CTok, lexer = calc_lex)]
def nk_sum(var p : Parser) : int {
    rule("sum", "NUM") <| $() => 1
    rule("sum", "'^'") <| $() : int {
        panic("nested boom")
    }
    rule("sum", "'('") <| $() : int {
        var q : Parser
        parser_open(q, p.err, "calc.txt")
        var v = 0
        try {
            v = nk_sum(q)
        } recover {
            unsafe {
                delete q
            }
            bison_panic_again()
        }
        unsafe {
            delete q
        }
        return v + 100
    }
    rule("sum", "sum NUM") <| $(s : int; n : FlexToken) => s + 1
    root("sum")
}

//! `nk_list` over `p` as an int: its length
def nk_list_len(var p : Parser) : int {
    var inscope l <- nk_list(p)
    return length(l)
}

//! `n` outer parses of `(` whose nested parse of `nested` panics, each recovered by the caller,
//! which then releases the outer context: the live heap bytes they leave and the last panic's text
def nk_panics(parse : function<(var p : Parser) : int>; release : function<() : void>; nested : string;
              n : int) : tuple<bytes : uint64; text : string> {
    var text = ""
    let before = heap_bytes_allocated()
    for (_ in range(n)) {
        var q : Parser
        parser_open(q, "(", "calc.txt")
        q.err = nested
        try {
            invoke(parse, q)
        } recover {
            text = clone_string(this_context().last_exception)
            invoke(release)
        }
        unsafe {
            delete q
        }
    }
    return (bytes = heap_bytes_allocated() - before, text = text)
}

[test(description = "a panic out of a nested parse's action frees the nested context and still reaches the caller with its text: after a warm-up, 10 and then 20 outer parses whose nested parse panics leave 0 live bytes, for a moved and a copied result, the caller's recover sees 'nested boom' as a direct panic gives it, and after the release the next ordinary parse over the outer context is right and allocates nothing")]
def test_nested_panic_frees_context(t : T?) {
    let cases <- [(@@nk_list_len, @@nk_list_release, 6), (@@nk_sum, @@nk_sum_release, 3)]
    for (c in cases) {
        nk_panics(c._0, c._1, "^", 3)
        let a = nk_panics(c._0, c._1, "^", 10)
        let b = nk_panics(c._0, c._1, "^", 20)
        t |> equal(a.bytes, 0ul)
        t |> equal(b.bytes, 0ul)
        t |> equal(b.text, "nested boom\n")
        var q : Parser
        parser_open(q, "1 2 3", "calc.txt")
        t |> equal(invoke(c._0, q), c._2)
        parser_open(q, "1 2 3", "calc.txt")
        let before = heap_bytes_allocated()
        t |> equal(invoke(c._0, q), c._2)
        t |> success(!q.failed, q.err)
        t |> equal(heap_bytes_allocated() - before, 0ul)
        unsafe {
            delete q
        }
    }
    var direct = ""
    try {
        var q : Parser
        parser_open(q, "^", "calc.txt")
        nk_sum(q)
    } recover {
        direct = clone_string(this_context().last_exception)
        nk_sum_release()
    }
    t |> equal(direct, "nested boom\n")
}

[test(description = "an on_error hook that asks for the expected set on every refusal holds the heap flat: after a warm-up, 10 and then 20 parses of lz_narrow refused at a token and at the end of input, whose hook calls expected() each time, leave the live heap where it was")]
def test_hook_expected_heap_flat(t : T?) {
    lz_mode = "read"
    for (src in ["1 + * 3", "1 +"]) {
        for (n in [3, 10, 20]) {
            let before = heap_bytes_allocated()
            for (_ in range(n)) {
                var q : Parser
                parser_open(q, src, "calc.txt")
                lz_narrow(q)
                t |> success(q.failed, src)
                unsafe {
                    delete q
                }
            }
            let left = heap_bytes_allocated() - before
            t |> equal(left, 0ul, "{src} x{n}") if (n > 3)
        }
    }
    lz_mode = "takes"
}
