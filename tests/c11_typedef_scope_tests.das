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
