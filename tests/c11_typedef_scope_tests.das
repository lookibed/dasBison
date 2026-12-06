options gen2
options indenting = 4

require dastest/testing_boost public
require daslib/strings_boost
require ../examples/c11/c11_parser.das

//! the C.1 probe's typedef-scope cases, each after `typedef int T;`, and the words of each as the
//! parser must take them - clang's reading of the case: `t` a typedef name, `i` an identifier
let private CASES <- [
    ("T a;", "T:t a:i"),
    ("void f1(void) \{ int T; T = 1; \}", "f1:i T:i T:i"),
    ("void f2(void) \{ T (x); x = 1; \}", "f2:i T:t x:i x:i"),
    ("int f3(int x) \{ return (T) - x; \}", "f3:i x:i T:t x:i"),
    ("void f4(void) \{ T * x; x = 0; \}", "f4:i T:t x:i x:i"),
    ("void f5(void) \{ \{ typedef char T; T c; \} T d; \}", "f5:i T:i T:t c:i T:t d:i"),
    ("void f6(T T) \{ T = 2; \}", "f6:i T:t T:i T:i"),
    ("void f7(void) \{ for (int T = 0; T < 1; T++) ; T y; \}", "f7:i T:i T:i T:i T:t y:i"),
    ("struct s1 \{ T T; int z; \};", "s1:i T:t T:i z:i"),
    ("void f8(void) \{ unsigned T; T = 3; \}", "f8:i T:i T:i"),
    ("void f9(int T) \{ T = 4; \}", "f9:i T:i T:i"),
    ("void f10(void) \{ enum \{ T = 5 \}; int q = T; \}", "f10:i T:i q:i T:i"),
    ("int f12(T);", "f12:i T:t"),
    ("void f13(void) \{ struct T \{ int a; \} s; T t; \}", "f13:i T:i a:i s:i T:t t:i"),
    ("void f14(void) \{ T T; T = 6; \}", "f14:i T:t T:i T:i"),
    ("void f15(void) \{ for (int T = 0; T < 1; T++) \{ T = 2; \} T z; \}", "f15:i T:i T:i T:i T:i T:t z:i"),
    ("int f16(a, b) T a; int b; \{ return a + b; \}", "f16:i a:i b:i T:t a:i b:i a:i b:i"),
    ("void f17(void) \{ int x = sizeof(T), T = 1; \}", "f17:i x:i T:t T:i"),
    ("void f18(void) \{ int T = 1; \{ T * 2; \} \}", "f18:i T:i T:i")
]

//! the words the parser took from `src`, as `text:t` / `text:i`, or its error
def private words_of(src : string) : string {
    let r <- parse_c11_words(src, "case.c")
    return r.res.err if (!r.res.accepted)
    return join([for (w in r.words); "{w.text}:{w.kind == int(CTok.TYPEDEF_NAME) ? "t" : "i"}"], " ")
}

[test(description = "each of the 19 typedef-scope cases parses, the parser taking every word as clang reads it: block, for, prototype, function-body and enumerator scopes, a typedef name redeclared as an ordinary name, tags, members and K&R parameters")]
def test_typedef_scope_cases(t : T?) {
    for (c in CASES) {
        t |> equal(words_of("typedef int T;\n{c._0}"), "T:i {c._1}", c._0)
    }
}

[test(description = "the 19 cases as one translation unit, as the probe's file holds them, parse with the same words")]
def test_typedef_scope_file(t : T?) {
    let src = "typedef int T;\n" + join([for (c in CASES); c._0], "\n")
    t |> equal(words_of(src), "T:i " + join([for (c in CASES); c._1], " "))
}

[test(description = "a scope that ends gives the name back: a typedef of a block, a prototype's parameter and an enumerator of an if's or a while's condition are out of scope after it, and a use that needs the typedef is refused at the next word")]
def test_scope_ends(t : T?) {
    t |> equal(words_of("void g(void) \{ \{ typedef int U; \} U x; \}"),
               "case.c:1:37: unexpected IDENTIFIER, expected one of: '(', ',', ':', '[', '.', PTR_OP, INC_OP, DEC_OP, '&', '*', '+', '-', '/', '%', LEFT_OP, RIGHT_OP, '<', '>', LE_OP, GE_OP, EQ_OP, NE_OP, '^', '|', AND_OP, OR_OP, '?', '=', MUL_ASSIGN, DIV_ASSIGN, MOD_ASSIGN, ADD_ASSIGN, SUB_ASSIGN, LEFT_ASSIGN, RIGHT_ASSIGN, AND_ASSIGN, XOR_ASSIGN, OR_ASSIGN, ';'")
    t |> equal(words_of("typedef int T; int g(int T); T x;"), "T:i g:i T:i T:t x:i")
    t |> equal(words_of("typedef int T; void g(void) \{ if (sizeof(enum \{ T = 1 \})) ; T y; \}"),
               "T:i g:i T:i T:t y:i")
    t |> equal(words_of("typedef int T; void g(void) \{ while (sizeof(enum \{ T = 1 \})) ; T y; \}"),
               "T:i g:i T:i T:t y:i")
}

//! a function definition's body holds the parameters of its declarator's own list - the first one
//! after the name - and no other list's; each source and its words as clang reads them
let private OWN_LIST_CASES <- [
    ("typedef int T; typedef int U; int (*f(int T))(int U) \{ U x = T; return 0; \}",
     "T:i U:i f:i T:i U:i U:t x:i T:i"),
    ("typedef int T; typedef int U; int (*f(int U))(int T) \{ T y; return 0; \}",
     "T:i U:i f:i U:i T:i T:t y:i"),
    ("typedef int A; typedef int B; typedef int C; int (*(*f(int A))(int B))(int C) \{ B b = A; C c = b; return 0; \}",
     "A:i B:i C:i f:i A:i B:i C:i B:t b:i A:i C:t c:i b:i"),
    ("typedef int T; void g(int (*cb)(int T), int U) \{ T a = U; (void)a; (void)cb; \}",
     "T:i g:i cb:i T:i U:i T:t a:i U:i a:i cb:i"),
    ("typedef int T; typedef int (*FP)(int T); FP h(int U) \{ T z = U; (void)z; return 0; \}",
     "T:i FP:i T:i FP:t h:i U:i T:t z:i U:i z:i"),
    ("typedef int U; int (*k(a))(int U) int a; \{ U u = a; (void)u; return 0; \}",
     "U:i k:i a:i U:i a:i U:t u:i a:i u:i"),
    ("typedef int T; int (*p(int T))(int U); void q(void) \{ T t = 0; (void)t; \}",
     "T:i p:i T:i U:i q:i T:t t:i t:i"),
    ("typedef int T; void m(int (T)) \{ T t = 0; (void)t; \}", "T:i m:i T:t T:t t:i t:i"),
    ("void n(int (x)) \{ x = 1; \}", "n:i x:i x:i"),
    ("typedef int T; void r(int a[sizeof(int (*)(int T))], int (*cb)(int (*)(int T))) \{ T t = 0; (void)t; (void)a; (void)cb; \}",
     "T:i r:i a:i T:i cb:i T:i T:t t:i t:i a:i cb:i"),
    ("typedef int T; int ((f))(int T) \{ return T; \}", "T:i f:i T:i T:i"),
    ("typedef int T; int (*f(int T))(void (*cb)(int Z)) \{ T = 0; return 0; \} T w;", "T:i f:i T:i cb:i Z:i T:i T:t w:i"),
    ("typedef int T; int kr(a) int a; \{ T t = a; return t; \}", "T:i kr:i a:i a:i T:t t:i a:i t:i"),
    ("typedef int T; int kr2(a) struct \{ int (*g)(int T); \} a; \{ T t = 0; (void)a; return t; \}",
     "T:i kr2:i a:i g:i T:i a:i T:t t:i a:i t:i"),
    ("typedef int T; struct s \{ int (*fp)(int T); struct \{ T y; \} z; \};", "T:i s:i fp:i T:i T:t y:i z:i"),
    ("typedef int T; int (*fp)(int T) = \{ (int (*)(T))0 \};", "T:i fp:i T:i T:t"),
    ("typedef int T; int (*fp)(int T), y = sizeof((int)\{ (T)0 \});", "T:i fp:i T:i y:i T:t")
]

[test(description = "a function definition's body declares the parameters of its own list only: a function returning a function pointer, three levels of it, a parameter's own function-pointer list, a typedef'd return, K&R, a declaration before another definition, parenthesized names and abstract declarators; a struct member's or an initialized declarator's list declares nothing in a later brace")]
def test_function_own_parameter_list(t : T?) {
    for (c in OWN_LIST_CASES) {
        t |> equal(words_of(c._0), c._1, c._0)
    }
}

[test(description = "a name of a list other than the function's own is no parameter of the body, and the own list's name is no type there: each use clang refuses is refused")]
def test_other_list_refused(t : T?) {
    t |> success(!parse_c11("typedef int T; typedef int U; int (*f(int T))(int U) \{ U = 1; return 0; \}").accepted)
    t |> success(!parse_c11("typedef int T; typedef int U; int (*f(int T))(int U) \{ T x; return 0; \}").accepted)
    t |> success(!parse_c11("typedef int T; void g(int (*cb)(int T)) \{ T = 1; \}").accepted)
}

[test(description = "inside its scope a name an ordinary declaration or a parameter shadows is an identifier, so a use of it as a type is refused")]
def test_shadow_refuses_type_use(t : T?) {
    t |> success(!parse_c11("typedef int T; void g(void) \{ int T; T x; \}").accepted)
    t |> success(!parse_c11("typedef int T; void g(int T) \{ T x; \}").accepted)
    t |> success(!parse_c11("typedef int T; void g(void) \{ for (int T = 0; ; ) \{ T x; \} \}").accepted)
    t |> success(!parse_c11("typedef int T; void g(void) \{ enum \{ T \}; T x; \}").accepted)
}

//! after `typedef int T;`, the words of each source as clang reads them: only a block, a selection
//! or iteration statement and a parameter list are scopes of ordinary names - an enumerator of a
//! struct body, an initializer, a compound literal or a call is the enclosing scope's - and a
//! block read past an if is the if's sibling
let private SCOPE_CASES <- [
    ("void a(void) \{ struct S3 \{ enum \{ T = 1 \} e; \} s; int x; x = T; (void)s; \} T w;", "a:i S3:i T:i e:i s:i x:i x:i T:i s:i T:t w:i"),
    ("void a(void) \{ int b[] = \{ sizeof(enum \{ T = 2 \}) \}; int x; x = T; (void)b; \} T w;", "a:i b:i T:i x:i x:i T:i b:i T:t w:i"),
    ("void a(void) \{ int b[][1] = \{ \{ sizeof(enum \{ T = 2 \}) \} \}; int x; x = T; (void)b; \} T w;", "a:i b:i T:i x:i x:i T:i b:i T:t w:i"),
    ("void a(void) \{ int *p = (int[])\{ sizeof(enum \{ T = 3 \}) \}; int x; x = T; (void)p; \} T w;", "a:i p:i T:i x:i x:i T:i p:i T:t w:i"),
    ("void a(void) \{ int x; x = sizeof(struct \{ enum \{ T = 1 \} m; \}) + T; \} T w;", "a:i x:i x:i T:i m:i T:i T:t w:i"),
    ("void a(void) \{ int T = 0; int b[] = \{ T \}; (void)b; \} T w;", "a:i T:i b:i T:i b:i T:t w:i"),
    ("void a(void) \{ int T = 0; int b[][1] = \{ \{ T \} \}; (void)b; \} T w;", "a:i T:i b:i T:i b:i T:t w:i"),
    ("int f(int); void a(void) \{ int x = f(sizeof(enum \{ T = 1 \})); x = T; \}", "f:i a:i x:i f:i T:i x:i T:i"),
    ("void a(enum \{ T \} x); T y;", "a:i T:i x:i T:t y:i"),
    ("void a(enum \{ T \} x) \{ (void)x; \} T z;", "a:i T:i x:i x:i T:t z:i"),
    ("void a(enum \{ T \} x) \{ int y = T; (void)x; (void)y; \}", "a:i T:i x:i y:i T:i x:i y:i"),
    ("void a(int x) \{ if (sizeof(enum \{ T = 1 \})) ; \{ T y; y = 0; \} \}", "a:i x:i T:i T:t y:i y:i"),
    ("void a(void) \{ if (1) ; \{ typedef int U; U u; (void)u; \} T t; (void)t; \}", "a:i U:i U:t u:i u:i T:t t:i t:i")
]

[test(description = "an enumerator belongs to the innermost block, statement or parameter-list scope as clang has it - not to a struct body, an initializer, a compound literal or a call - and a block whose brace was read past an if's statement is the if's sibling, not its child")]
def test_ordinary_name_scopes(t : T?) {
    for (c in SCOPE_CASES) {
        t |> equal(words_of("typedef int T;\n{c._0}"), "T:i {c._1}", c._0)
    }
}

//! after `typedef int T;`, the words of each source as clang reads them: a declarator's name
//! through parentheses and after `_Atomic(...)`, and the name's scope from the end of its declarator
let private DECLARATOR_CASES <- [
    ("void g(void) \{ int (*T)(void); T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ int (*T)[3]; T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ int (T); T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ T (T); T = 0; \}", "g:i T:t T:i T:i"),
    ("void g(void) \{ _Atomic(int) T; T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ _Atomic(T) T; T = 0; \}", "g:i T:t T:i T:i"),
    ("void g(void) \{ int (*(T))(void); T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ int ((T)); T = 0; \}", "g:i T:i T:i"),
    ("void g(void) \{ T (*T); T = 0; \}", "g:i T:t T:i T:i"),
    ("void g(void) \{ int x = 0; x = (T)x; \}", "g:i x:i x:i T:t x:i"),
    ("void g(void) \{ int x = sizeof(T); (void)x; \}", "g:i x:i T:t x:i"),
    ("void g(void) \{ int a = 2, b = a * (T)3; (void)b; \}", "g:i a:i b:i a:i T:t b:i"),
    ("typedef int (T2); T2 x;", "T2:i T2:t x:i"),
    ("void a(void) \{ T T = sizeof(T); \}", "a:i T:t T:i T:i"),
    ("void a(void) \{ int T = sizeof(T); \}", "a:i T:i T:i"),
    ("void a(void) \{ T *T = sizeof(*T) ? 0 : 0; \}", "a:i T:t T:i T:i")
]

[test(description = "a typedef name is a declarator's name inside the declarator's parentheses and after _Atomic(...), stays a type in a cast, a sizeof and an initializer's cast, and is the declared object in its own initializer, as clang reads each")]
def test_declarator_names(t : T?) {
    for (c in DECLARATOR_CASES) {
        t |> equal(words_of("typedef int T;\n{c._0}"), "T:i {c._1}", c._0)
    }
}

//! after `typedef int T;`, a typedef name followed by `:` where a statement starts is a label; a
//! bit-field's type and a conditional's cast stay types
let private LABEL_CASES <- [
    ("void a(void) \{ T: ; goto T; \}", "a:i T:i T:i"),
    ("void a(void) \{ for (;;) T: ; goto T; \}", "a:i T:i T:i"),
    ("void a(int x) \{ if (x) T: ; else ; goto T; \}", "a:i x:i x:i T:i T:i"),
    ("void a(int x) \{ switch (x) \{ case 1: T: ; \} goto T; \}", "a:i x:i x:i T:i T:i"),
    ("void a(void) \{ T: ; T t = 0; (void)t; goto T; \}", "a:i T:i T:t t:i t:i T:i"),
    ("struct s \{ T : 3; T y; \};", "s:i T:t T:t y:i"),
    ("void a(int x) \{ int y = x ? (T)1 : 2; (void)y; \}", "a:i x:i y:i x:i T:t y:i")
]

[test(description = "a typedef name followed by a colon where a statement starts is a label, after a brace, a semicolon, a for's or an if's parenthesis and a case; a bit-field's type and a cast in a conditional stay types")]
def test_typedef_name_labels(t : T?) {
    for (c in LABEL_CASES) {
        t |> equal(words_of("typedef int T;\n{c._0}"), "T:i {c._1}", c._0)
    }
}

[test(description = "a source clang refuses for a word's kind is refused: an enumerator of a file-level struct body used as a type, a typedef name as a call's argument, an if's enumerator inside the block after it, a K&R declaration list's typedef used as an object in the body")]
def test_clang_refusals(t : T?) {
    t |> success(!parse_c11("typedef int T;\nstruct S3 \{ enum \{ T = 1 \} e; \} s; T y;").accepted)
    t |> success(!parse_c11("typedef int T;\nint f(int); void g(void) \{ f(T); \}").accepted)
    t |> success(!parse_c11("typedef int T;\nvoid a(void) \{ if (sizeof(enum \{ T = 1 \})) ; \{ int q = T; (void)q; \} \}").accepted)
    t |> success(!parse_c11("typedef int T;\nint f(a) typedef int a; \{ a = 1; return 0; \}").accepted)
}

[test(description = "an unbalanced brace, bracket or parenthesis is a syntax error, never a panic: a stray closing brace after enum or struct, at file level, a bracket closed by a brace, a stray closing parenthesis")]
def test_unbalanced_refused(t : T?) {
    for (src in ["enum E \}", "struct S \}", "\}", ")", "int a[ \}", "int x = (1 \}", "void f(void) \{ ) \}", "void f(void) \{ \} \}"]) {
        let r = parse_c11("typedef int T;\n{src}")
        t |> success(!r.accepted && find(r.err, "unexpected") >= 0, src)
    }
}

[test(description = "a declaration list after a declarator is refused unless the declarator's own list is an identifier list, as clang refuses it: after a parameter-type list, a returned function type's list, an empty list and a non-function declarator; a K&R list is accepted, a declaration list naming a parameter the list lacks is accepted (clang refuses it)")]
def test_knr_declaration_list(t : T?) {
    let refused = [
        ("typedef int T;\nint (*k(T))(int U) int T; \{ return 0; \}", "2:20"),
        ("typedef int T;\nint f(T) int T; \{ return 0; \}", "2:10"),
        ("int f(int a) int a; \{ return a; \}", "1:14"),
        ("int x int y; \{ \}", "1:7"),
        ("int f() int a; \{ return 0; \}", "1:9")
    ]
    for (c in refused) {
        let r = parse_c11(c._0)
        t |> equal(r.err, "{c._1}: a declaration list follows a declarator without an identifier list", c._0)
    }
    t |> success(parse_c11("int f(a, b) int a; int b; \{ return a + b; \}").accepted)
    t |> success(!parse_c11("int f(a) int a; \{ return a; \} int x int y; \{ \}").accepted)
    t |> success(parse_c11("int f(a) int b; \{ return 0; \}").accepted)
    t |> success(!parse_c11("typedef int T;\nint g(a, T) int a; \{ return a; \}").accepted)
}
