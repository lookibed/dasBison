options gen2
options indenting = 4
// live-heap tests run on the persistent heap: under dastest the default heap gives a freed block's
// bytes back to heap_bytes_allocated only when it is the block allocated last, so a grown array's old
// buffers, a rehashed table's and any block freed out of order stay counted
options persistent_heap = true

require dastest/testing_boost public
require daslib/strings_boost
require strings
require math
require flex/flex_macro
require bison/bison_macro
require _compile_issues
require _bison_run
require _lalr_fixtures

enum RTok {
    NUM = 256
    IF
    ELSE
    X
}

[flex]
def r_lex(var lx : FlexLexer) : bool {
    rule("[0-9]+(\\.[0-9]+)?") {
        lx |> emit(RTok.NUM)
    }
    rule("if") {
        lx |> emit(RTok.IF)
    }
    rule("else") {
        lx |> emit(RTok.ELSE)
    }
    rule("x") {
        lx |> emit(RTok.X)
    }
    rule("[\\-+*/(),^<]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ \\t\\r\\n]+") {
    }
}

%bison~ calc : float, tokens = RTok, lexer = r_lex
%nonassoc '<'
%left '+' '-'
%left '*' '/'
%right '^'
%right UMINUS
%expect 0
%rules
expr : expr '<' expr          { $$ = $1 < $3 ? 1.0 : 0.0 }
     | expr '+' expr          { $$ = $1 + $3 }
     | expr '-' expr          { $$ = $1 - $3 }
     | expr '*' expr          { $$ = $1 * $3 }
     | expr '^' expr          { $$ = pow($1, $3) }
     | '-' expr %prec UMINUS  { $$ = -$2 }
     | '(' expr ')'           { $$ = $2 }
     | NUM                    { $$ = to_float(text(p.lexer, $1)) }
     ;
%%

// a ladder whose unit rules pass their value on as `{ $$ = $1; }`
%bison~ pr_calc : int, tokens = RTok, lexer = r_lex
%type <int> a b
%rules
s : s '+' a { $$ = $1 + $3; }
  | a { $$ = $1; }
  ;
a : b { $$ = $1; }
  | '^' { $$ = 1; }
  ;
b : NUM { $$ = 7; }
  ;
%%

// `pr_calc` with its unit rules written without an action
[bison(tokens = RTok, lexer = r_lex)]
def pr_free(var p : Parser) : int {
    rule("s", "s '+' a") <| $(l, r : int) => l + r
    rule("s", "a")
    rule("a", "b")
    rule("a", "'^'") <| $() => 1
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

// `pr_calc` with its unit rules passing the value on through `x + 0`, which moves it
[bison(tokens = RTok, lexer = r_lex)]
def pr_moved(var p : Parser) : int {
    rule("s", "s '+' a") <| $(l, r : int) => l + r
    rule("s", "a") <| $(x : int) => x + 0
    rule("a", "b") <| $(x : int) => x + 0
    rule("a", "'^'") <| $() => 1
    rule("b", "NUM") <| $(n : FlexToken) => 7
}

[test(description = "the reader's \{ $$ = $1; \} is a pass-through: its ladder gives the value of the same ladder written without actions and its context is the action-less one's, smaller than that of a ladder whose unit actions move the value")]
def test_reader_pass_through(t : T?) {
    var p : Parser
    parser_open(p, "1 + 2 + 3", "")
    t |> equal(pr_calc(p), 21)
    let reader = typeinfo sizeof(make_pr_calc_stacks(0))
    t |> equal(reader, typeinfo sizeof(make_pr_free_stacks(0)))
    t |> success(reader < typeinfo sizeof(make_pr_moved_stacks(0)), "the moving ladder keeps a stack per rule")
}

[test(description = "the %bison~ calculator evaluates by its precedence lines: %right groups 2^3^2 to the right, %nonassoc refuses a < b < c, %prec lifts unary minus above ^ so -2^2 is 4, and a refused token reports as [bison] does")]
def test_calc(t : T?) {
    t |> equal(run_parser(@@calc, "1+2*3"), "7")
    t |> equal(run_parser(@@calc, "(1+2)*3"), "9")
    t |> equal(run_parser(@@calc, "2-3-4"), "-5")
    t |> equal(run_parser(@@calc, "-2*-(3+1)"), "8")
    t |> equal(run_parser(@@calc, "2^3^2"), "512")
    t |> equal(run_parser(@@calc, "-2^2"), "4")
    t |> equal(run_parser(@@calc, "2*3^2"), "18")
    t |> equal(run_parser(@@calc, "1+1<3"), "1")
    t |> equal(run_parser(@@calc, "1<2<3"),
               "0 calc.txt:1:4: unexpected '<', expected one of: '+', '-', '*', '^', end of input")
    t |> equal(run_parser(@@calc, "1+"),
               "0 calc.txt:1:3: unexpected end of input, expected one of: '-', '(', NUM")
    t |> equal(run_parser(@@calc, "2*(3\n+)"),
               "0 calc.txt:2:2: unexpected ')', expected one of: '-', '(', NUM")
}

// the dangling else: one shift/reduce conflict, declared by %expect 1 and resolved by the default shift
%bison~ ifs : string, tokens = RTok, lexer = r_lex
%expect 1
%rules
stmt : IF stmt                { $$ = "if({$2})" }
     | IF stmt ELSE stmt      { $$ = "if({$2}, {$4})" }
     | X                      { $$ = "x" }
     ;
%%

[test(description = "the dangling else in text form binds else to the inner if, with %expect 1 naming its conflict")]
def test_dangling_else(t : T?) {
    var p : Parser
    parser_open(p, "if if x else x")
    t |> equal(ifs(p), "if(if(x, x))")
    parser_open(p, "if x else if x else x")
    t |> equal(ifs(p), "if(x, if(x, x))")
}

// one reduce/reduce conflict on NUM after X, declared by %expect-rr 1 and resolved by rule order
%bison~ rr_text : string, tokens = RTok, lexer = r_lex
%expect-rr 1
%type <string> a b
%rules
s : a NUM { $$ = "s({$1})" }
  | b NUM { $$ = "s({$1})" }
  ;
a : X { $$ = "a" } ;
b : X { $$ = "b" } ;
%%

[test(description = "%expect-rr N is the annotation's expected_rr: the text grammar with one reduce/reduce conflict compiles, and the conflict goes to the production written first")]
def test_expect_rr(t : T?) {
    var p : Parser
    parser_open(p, "x 1")
    t |> equal(rr_text(p), "s(a)")
    let out = bison_reader_source(" e : int, tokens = T, lexer = lx\n%expect 1\n%expect-rr 2\n%rules\ne : N \{ $$ = 1 \} ;\n")
    t |> equal(out.err, "")
    var inscope lines <- split(out.source, "\n")
    t |> equal(lines[0], "[bison(tokens = T, lexer = lx, expected = 1, expected_rr = 2)] def e(var p : Parser) : int \{")
}

// the effects the actions of `sums` and `marks` ran, in reduce order
var private g_log : array<string>

// the root is `doc`, not the first rule; `items` is typed by %type, the root by the header
%bison~ sums : string, tokens = RTok, lexer = r_lex
%start doc
%type <int> items
%rules
items : items ',' NUM   {
            let v = to_int(text(p.lexer, $3))
            g_log |> push("+{v}")
            $$ = $1 + v
        }
      | NUM             { $$ = to_int(text(p.lexer, $1)) }
      ;
doc : '(' items ')'     { return "sum {$2}" }
    | '(' ')'           { $$ = "empty" }
    | marks             { $$ = "marks" }
    ;
marks : marks X         { g_log |> push("x") }
      | X               { g_log |> push("x") }
      ;
%%

[test(description = "%start names the root; a block action runs its statements and ends in $$ = or return; %type types a rule an action reads; a rule without $$ yields nothing and runs for its effect")]
def test_start_and_blocks(t : T?) {
    g_log |> clear()
    var p : Parser
    parser_open(p, "(1, 2, 39)")
    t |> equal(sums(p), "sum 42")
    t |> equal(g_log, ["+2", "+39"])
    parser_open(p, "()")
    t |> equal(sums(p), "empty")
    g_log |> clear()
    parser_open(p, "x x")
    t |> equal(sums(p), "marks")
    t |> equal(g_log, ["x", "x"])
    parser_open(p, "1, 2")
    sums(p)
    t |> equal(p.err, "1:1: unexpected NUM, expected one of: '(', X")
}

[test(description = "the source the reader writes keeps every rule and every line of an action on the line it was written on")]
def test_line_preserving_source(t : T?) {
    let text = " e : int, tokens = T, lexer = lx\n%left '+'\n\n%rules\ne : e '+' e \{\n    $$ = $1 + $3\n\}\n  | N \{ $$ = 1 \} ;\n"
    let out = bison_reader_source(text)
    t |> equal(out.err, "")
    let lines <- split(out.source, "\n")
    t |> equal(count(out.source, "\n"), count(text, "\n") + 1)   // the `}` takes the `%%` line
    t |> equal(lines[0], "[bison(tokens = T, lexer = lx)] def e(var p : Parser) : int \{")
    t |> equal(lines[1], "prec_left(\"'+'\")")
    t |> equal(lines[4], "rule(\"e\", \"e '+' e\") <| $(_1 : int; _3 : int) : int \{")
    t |> equal(lines[5], "    return _1 + _3")
    t |> equal(lines[7], "rule(\"e\", \"N\") <| $() : int \{ return 1 \}")
    t |> equal(lines[8], "\}")
}

[test(description = "%start before a precedence line puts root on its own line, the precedence call on the next")]
def test_start_line(t : T?) {
    let text = " e : int, tokens = T, lexer = lx\n%start e\n%left '+'\n%rules\ne : e '+' e \{ $$ = 1 \} ;\n"
    let out = bison_reader_source(text)
    t |> equal(out.err, "")
    let lines <- split(out.source, "\n")
    t |> equal(count(out.source, "\n"), count(text, "\n") + 1)
    t |> equal(lines[1], "root(\"e\")")
    t |> equal(lines[2], "prec_left(\"'+'\")")
}

[test(description = "a comment on a declaration line is no part of it: // to the end and /* */ within the line, a quoted / kept")]
def test_declaration_comments(t : T?) {
    let text = (" e : int, tokens = T, lexer = lx\n%left '+' '-' // additive\n"
        + "%left '/' /* division */ '*'  // multiplicative\n%expect 0 // none\n%start e // root\n"
        + "%rules\ne : e '+' e \{ $$ = 1 \} ;\n")
    let out = bison_reader_source(text)
    t |> equal(out.err, "")
    let lines <- split(out.source, "\n")
    t |> equal(lines[0],
               "[bison(tokens = T, lexer = lx, expected = 0)] def e(var p : Parser) : int \{")
    t |> equal(lines[1], "prec_left(\"'+'\", \"'-'\")")
    t |> equal(lines[2], "prec_left(\"'/'\", \"'*'\")")
}

[test(description = "%define lr.default-reduction VALUE is the annotation's default_reduction, after expected; without it the annotation has none")]
def test_define_default_reduction(t : T?) {
    for (v in ["most", "consistent", "accepting"]) {
        let text = (" e : int, tokens = T, lexer = lx\n%expect 0\n%define lr.default-reduction {v} // bison's\n"
            + "%rules\ne : N \{ $$ = 1 \} ;\n")
        let out = bison_reader_source(text)
        t |> equal(out.err, "")
        var inscope lines <- split(out.source, "\n")
        t |> equal(lines[0], "[bison(tokens = T, lexer = lx, expected = 0, default_reduction = \"{v}\")] def e(var p : Parser) : int \{")
    }
}

[test(description = "a block comment in an action is copied as written: a brace in it does not close the action, a $n in it is not read, nested comments balance and its lines are kept")]
def test_action_comments(t : T?) {
    let text = (" e : int, tokens = T, lexer = lx\n%rules\ne : N \{ /* } */ $$ = 1 \}\n"
        + "  | N N \{ /* $1 */ $$ = 2 \}\n  | N N N \{ /* a /* nested } */\n  comment */ $$ = 3 \}\n"
        + "  | N N N N \{ $$ = 4 \} ;\n")
    let out = bison_reader_source(text)
    t |> equal(out.err, "")
    let lines <- split(out.source, "\n")
    t |> equal(count(out.source, "\n"), count(text, "\n") + 1)
    t |> equal(lines[2], "rule(\"e\", \"N\") <| $() : int \{ /* } */ return 1 \}")
    t |> equal(lines[3], "rule(\"e\", \"N N\") <| $() : int \{ /* $1 */ return 2 \}")
    t |> equal(lines[4], "rule(\"e\", \"N N N\") <| $() : int \{ /* a /* nested } */")
    t |> equal(lines[5], "  comment */ return 3 \}")
    t |> equal(lines[6], "rule(\"e\", \"N N N N\") <| $() : int \{ return 4 \}")
}

[test(description = "the reader places every call on its line: two alternatives of one line joined by ;, an action whose string or comment spans lines, an action on the line after its symbols, an empty alternative on the line of its terminator")]
def test_line_placement(t : T?) {
    let text = (" e : int, tokens = T, lexer = lx\n%left '+'\n%rules\n"
        + "e : N \{ $$ = 1 \} | N N \{ $$ = 2 \}\n"
        + "  | N N N \{ $$ = \"a\nb\" == \"\" ? 3 : 4 \}\n"
        + "  | N '+'\n    \{ $$ = 5 \}\n"
        + "  | N N N N \{ /* a\n b */ $$ = 6 \}\n"
        + "  | f \{ $$ = 7 \}\n  ;\n"
        + "f : N\n  |\n  ;\n")
    let out = bison_reader_source(text)
    t |> equal(out.err, "")
    let lines <- split(out.source, "\n")
    t |> equal(count(out.source, "\n"), count(text, "\n") + 1)
    t |> equal(lines[3], ("rule(\"e\", \"N\") <| $() : int \{ return 1 \}; "
        + "rule(\"e\", \"N N\") <| $() : int \{ return 2 \}"))
    t |> equal(lines[4], "rule(\"e\", \"N N N\") <| $() : int \{ return \"a")
    t |> equal(lines[5], "b\" == \"\" ? 3 : 4 \}")
    t |> equal(lines[6], "")
    t |> equal(lines[7], "rule(\"e\", \"N '+'\") <| $() : int \{ return 5 \}")
    t |> equal(lines[8], "rule(\"e\", \"N N N N\") <| $() : int \{ /* a")
    t |> equal(lines[9], " b */ return 6 \}")
    t |> equal(lines[10], "rule(\"e\", \"f\") <| $() : int \{ return 7 \}")
    t |> equal(lines[12], "rule(\"f\", \"N\")")
    t |> equal(lines[13], "")
    t |> equal(lines[14], "rule(\"f\", \"\")")
    t |> equal(lines[15], "\}")
}

// `e` reads `$2`, so its action takes every value: `v`'s too when `v` yields one
def private return_probe(v_action : string) : BisonReaderOutput {
    return bison_reader_source(" e : int, tokens = T, lexer = lx\n%rules\ne : v N \{ $$ = $2 \} ;\n"
        + "v : '(' \{ {v_action} \} ;\n")
}

[test(description = "an action returns a value when the token after return, past blanks and comments, is not ; } ) or the line's end: return(0) and a parenthesis that opens a multi-line value yield; return before ; } ) a comment or the line's end does not")]
def test_return_value(t : T?) {
    for (valued in ["return(0)", "return (\n0)", "return /* c */ 0"]) {
        let out = return_probe(valued)
        t |> equal(out.err, "$1 is 'v', whose type the text does not declare: `%type <Type> v`",
                   valued)
    }
    for (bare in ["return  ;", "return /* none */ ;", "return // none\n", "return", "return\n",
                  "(return)"]) {
        let out = return_probe(bare)
        t |> equal(out.err, "", bare)
        t |> success(find(out.source, "<| $(_2 : FlexToken) : int") >= 0, out.source)
    }
}

// line `n` of the reader's output, or its error
def private out_line(out : BisonReaderOutput; n : int) : string {
    return "error at {out.line}: {out.err}" if (!empty(out.err))
    let lines <- split(out.source, "\n")
    return n < length(lines) ? lines[n] : "no line {n}"
}

// the reader's output for `rules` after a header of `e : int` and an empty declaration section
def private rules_source(rules : string) : BisonReaderOutput =>
    bison_reader_source(" e : int, tokens = T, lexer = lx\n%rules\n" + rules)

[test(description = "the reader lexes comments between rules, quoted quotes and braces, character literals and // in actions, $ before a non-digit, %empty, %prec with a quoted character, CRLF and nested types in the header and %type")]
def test_reader_lexing(t : T?) {
    let between = rules_source("e : f \{ $$ = 1 \} ;\n// one \} here\n/* two\n \} */\nf : N ;\n")
    t |> equal(out_line(between, 6), "rule(\"f\", \"N\")")
    let quote = rules_source("e : N '\\'' '\{' N '\}' \{ $$ = 1 \} ;\n")
    t |> equal(out_line(quote, 2),
               "rule(\"e\", \"N '\\\\'' '\\\{' N '\\\}'\") <| $() : int \{ return 1 \}")
    let chars = rules_source("e : N \{ let c = '\}'; $$ = 1 // \}\n \}\n  | N N \{ $$ = 2 \} ;\n")
    t |> equal(out_line(chars, 2),
               "rule(\"e\", \"N\") <| $() : int \{ let c = '\}'; return 1 // \}")
    t |> equal(out_line(chars, 4), "rule(\"e\", \"N N\") <| $() : int \{ return 2 \}")
    let dollar = rules_source("e : N \{ $$ = $x \} ;\n")
    t |> equal(out_line(dollar, 2), "rule(\"e\", \"N\") <| $() : int \{ return $x \}")
    let none = rules_source("e : f N \{ $$ = 1 \} ;\nf : %empty | N ;\n")
    t |> equal(out_line(none, 3), "rule(\"f\", \"\"); rule(\"f\", \"N\")")
    let prec = bison_reader_source(" e : int, tokens = T, lexer = lx\n%left '*'\n%rules\n"
        + "e : '-' N %prec '*' \{ $$ = 1 \} ;\n")
    t |> equal(out_line(prec, 3), "rule(\"e\", \"'-' N %prec '*'\") <| $() : int \{ return 1 \}")
    let lf = (" e : int, tokens = T, lexer = lx\n%left '+'\n%rules\ne : e '+' N \{\n $$ = 1 \}\n"
        + "  | N \{ $$ = 2 \}\n  ;\n")
    let crlf = bison_reader_source(replace(lf, "\n", "\r\n"))
    t |> equal(crlf.err, "")
    t |> equal(replace(crlf.source, "\r", ""), bison_reader_source(lf).source)
    let types = bison_reader_source(" e : array<tuple<int, float>>, tokens = T, lexer = lx\n"
        + "%type <table<string; array<int>>> f\n%rules\ne : f \{ $$ = [(1, 2.0)] \} ;\n"
        + "f : N \{ $$ = \{\"a\" => [1]\} \} ;\n")
    t |> equal(out_line(types, 0), "[bison(tokens = T, lexer = lx)] def e(var p : Parser) : array<tuple<int, float>> \{")
    t |> equal(out_line(types, 4), "rule(\"f\", \"N\") <| $() : table<string; array<int>> \{ return \{\"a\" => [1]\} \}")
}

//! a module with a lexer of `NUM` and punctuation and a `%bison~ bad : int` grammar of `decls` and
//! `rules`; the `%bison~` header is line 20
def private reader_module(decls, rules : string) : string {
    let head = ("options gen2\nrequire strings\nrequire flex/flex_macro\nrequire bison/bison_macro\n"
        + "enum E \{\n    NUM = 256\n\}\n[flex]\ndef lx(var lx : FlexLexer) : bool \{\n"
        + "    rule(\"[0-9]+\") \{\n        lx |> emit(E.NUM)\n    \}\n"
        + "    rule(\"[+()]\") \{\n        lx |> emit(first_character(text(lx)))\n    \}\n\}\n\n\n\n")
    return head + "%bison~ bad : int, tokens = E, lexer = lx\n{decls}%rules\n{rules}%%\n"
}

[test(description = "a module the reader test helper writes compiles clean when its grammar is right")]
def test_clean_module(t : T?) {
    t |> equal(compile_issues("ok.das", reader_module("%left '+'\n", "e : e '+' e  \{ $$ = $1 + $3 \}\n  | NUM  \{ $$ = 1 \}\n  ;\n")), "")
}

[test(description = "$n on a valueless symbol, $n past the right-hand side, an unknown token, a missing %rules and a rule without ';' fail the compile at the line of the text")]
def test_errors(t : T?) {
    t |> run("$n on a quoted character") @(t : T?) {
        let issues = compile_issues("e1.das", reader_module("", "e : NUM  \{ $$ = 1 \}\n  | '(' e ')'  \{ $$ = $1 \}\n  ;\n"))
        t |> has_issue(issues, "$1 is '(', a quoted character, which carries no value")
        t |> has_issue(issues, "e1.das:23:")
    }
    t |> run("$n on a rule that yields nothing") @(t : T?) {
        let issues = compile_issues("e2.das", reader_module("", "e : v NUM  \{ $$ = $1 \}\n  ;\nv : '('  \{ \}\n  ;\n"))
        t |> has_issue(issues, "$1 is 'v', a rule that yields no value")
        t |> has_issue(issues, "e2.das:22:")
    }
    t |> run("$n past the right-hand side") @(t : T?) {
        let issues = compile_issues("e3.das", reader_module("", "e : NUM  \{\n    $$ = 1\n\}\n  | '(' e ')'  \{\n    $$ = $4\n\}\n  ;\n"))
        t |> has_issue(issues, "$4: the right-hand side of 'e' has 3 symbols")
        t |> has_issue(issues, "e3.das:26:")
    }
    t |> run("an unknown token name") @(t : T?) {
        let issues = compile_issues("e4.das", reader_module("", "e : NUM  \{ $$ = 1 \}\n  | NOPE  \{ $$ = 2 \}\n  ;\n"))
        t |> has_issue(issues, "'NOPE' is neither a rule nor a token")
        t |> has_issue(issues, "e4.das:23:")
    }
    t |> run("no %rules line") @(t : T?) {
        let src = replace(reader_module("%left '+'\n", ""), "%rules\n", "")
        let issues = compile_issues("e5.das", src)
        t |> has_issue(issues, "the rules section starts at a line `%rules`")
        t |> has_issue(issues, "e5.das:22:")
    }
    t |> run("a rule without ';'") @(t : T?) {
        let issues = compile_issues("e6.das", reader_module("", "e : NUM  \{ $$ = 1 \}\n  | v  \{ $$ = $1 \}\n\nv : NUM  \{ $$ = 2 \}\n  ;\n"))
        t |> has_issue(issues, "the rule 'e' ends with ';'")
        t |> has_issue(issues, "e6.das:23:")
    }
    t |> run("$n of an untyped rule") @(t : T?) {
        let issues = compile_issues("e7.das", reader_module("", "e : v  \{ $$ = $1 \}\n  ;\nv : NUM  \{ $$ = 2 \}\n  ;\n"))
        t |> has_issue(issues, "$1 is 'v', whose type the text does not declare: `%type <Type> v`")
        t |> has_issue(issues, "e7.das:22:")
    }
}

[test(description = "a type error inside an action is reported at the user's line in the %bison~ text")]
def test_action_error_line(t : T?) {
    let issues = compile_issues("a1.das", reader_module("", "e : NUM  \{\n    let s : string = 1\n    $$ = 1\n\}\n  ;\n"))
    t |> success(!empty(issues), "the action must not compile")
    t |> has_issue(issues, "a1.das:23:")
}

//! one reader error: the `%bison~` text, the error, and its 0-based line in the text
struct private ReaderError {
    text : string
    err : string
    line : int
}

//! every reader error case of `test_reader_errors`
def private reader_errors() : array<ReaderError> {
    let h = " e : int, tokens = T, lexer = lx\n%rules\n"
    let usage = "the header is `%bison~ name : Type, tokens = TokenEnum, lexer = scan`"
    let dollars = "$$ is written as `$$ = value`, which returns the value"
    return <- [
        ReaderError(text = h + "e : '' ;\n",
                    err = "a quoted character is one character between single quotes", line = 2),
        ReaderError(text = h + "e : ''' ;\n",
                    err = "a quoted character is one character between single quotes", line = 2),
        ReaderError(text = h + "e : N \{ $$ = \"abc \} ;\n",
                    err = "a string in the action ends at the end of the rules", line = 3),
        ReaderError(text = h + "e : N \{ $$ 1 \} ;\n", err = dollars, line = 2),
        ReaderError(text = h + "e : N \{ $$ == 1 \} ;\n", err = dollars, line = 2),
        ReaderError(text = h + "e : N \{ $$ = $0 \} ;\n",
                    err = "$0: the right-hand side of 'e' has 1 symbols", line = 2),
        ReaderError(text = h + "e : N \{ /* open \} ;\n",
                    err = "a comment in the action ends at the end of the rules", line = 3),
        ReaderError(text = h + "e : N \{ $$ = 1 ;\n",
                    err = "the action ends at the end of the rules", line = 3),
        ReaderError(text = h + "e : N %token \{ $$ = 1 \} ;\n",
                    err = "%token in a rule: only %prec and %empty belong there", line = 2),
        ReaderError(text = h + "e : N %prec \{ $$ = 1 \} ;\n", err = "%prec needs a token name",
                    line = 2),
        ReaderError(text = h + "e : N \{ $$ = 1 \} N ;\n",
                    err = "an action ends its alternative: '|' or ';' expected after it", line = 2),
        ReaderError(text = h + "e : N @ ;\n", err = "unexpected '@' in the rule 'e'", line = 2),
        ReaderError(text = h + "'e' : N ;\n",
                    err = "a rule starts with its name: `name : symbols \{ action \} | ... ;`",
            line = 2),
        ReaderError(text = h + "e N ;\n", err = "'e' is followed by ':'", line = 2),
        ReaderError(text = " e int, tokens = T, lexer = lx\n%rules\ne : N ;\n", err = usage,
                    line = 0),
        ReaderError(text = " e : int, tokens = T, lexer = lx, other = 1\n%rules\ne : N ;\n",
                    err = "{usage}, not `other = 1`", line = 0),
        ReaderError(text = " e : int, tokens = T, lexer = lx, builder = \"dasLR1\"\n%rules\ne : N ;\n",
                    err = "{usage}, not `builder = \"dasLR1\"`", line = 0),
        ReaderError(text = " e : int, tokens = T, lexer = lx, builder_check = true\n%rules\ne : N ;\n",
                    err = "{usage}, not `builder_check = true`", line = 0),
        ReaderError(text = " e : int, tokens = T\n%rules\ne : N ;\n", err = usage, line = 0),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%type int e\n%rules\ne : N ;\n",
                    err = "%type is `%type <Type> name ...`", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%left\n%rules\ne : N ;\n",
                    err = "%left names its tokens", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%expect x\n%rules\ne : N ;\n",
                    err = "%expect takes the number of shift/reduce conflicts", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%expect-rr -1\n%rules\ne : N ;\n",
                    err = "%expect-rr takes the number of reduce/reduce conflicts", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%token N\n%rules\ne : N ;\n",
                    err = "a declaration is %left, %right, %nonassoc, %expect N, %expect-rr N, %define lr.default-reduction VALUE, %start NAME or %type <Type> NAMES", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%define lr.default-reduction all\n%rules\ne : N ;\n",
                    err = "%define lr.default-reduction takes most, consistent or accepting", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%rules\n\n",
                    err = "the rules section holds no rule", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%start f\n%rules\ne : N ;\n",
                    err = "%start f: no rule has that name", line = 1),
        ReaderError(text = " e : int, tokens = T, lexer = lx\n%type <int> f\n%rules\ne : N ;\n",
                    err = "%type names 'f', which is no rule", line = 1)
    ]
}

[test(description = "every reader error names its cause and the line of the text it is on: quoted characters, unterminated strings, comments and actions, $$ without =, $0, directives in a rule, symbols after an action, a rule's name and colon, the header, every declaration and the rules section")]
def test_reader_errors(t : T?) {
    let cases <- reader_errors()
    for (c in cases) {
        let out = bison_reader_source(c.text)
        t |> equal(out.err, c.err, c.text)
        t |> equal(out.line, c.line, c.text)
        t |> equal(out.source, "", c.text)
    }
}

[test(description = "the reader frees its working storage on every path: after a warm-up, 10 and then 20 translations of a grammar with precedence and actions, and of every text of test_reader_errors, leave the live heap where it was")]
def test_reader_heap_flat(t : T?) {
    var inscope texts <- [for (c in reader_errors()); c.text]
    texts |> push(" e : int, tokens = T, lexer = lx\n%left '+'\n%rules\ne : e '+' e \{ $$ = $1 + $3 \}\n  | N \{ $$ = 1 \} ;\n")
    for (i, text in count(), texts) {
        expect_heap_flat(t, "reader text {i}: {text}") {
            bison_reader_source(text)
        }
    }
}
