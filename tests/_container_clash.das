options gen2
options indenting = 4

module _container_clash shared public

require bison/bison_macro
require flex/flex_macro
require strings

enum CcTok {
    NUM = 256
}

[flex]
def private cc_lex(var lx : FlexLexer) : bool {
    rule("[astwbmuvdefn;+!#*-]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ ]+") {
    }
}

[flex]
def private cc_lex2(var lx : FlexLexer) : bool {
    rule("[A-Za-z;+!#*-]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ ]+") {
    }
}

var private g_user = 0
var private g_made = 0
var private g_fin = 0
var private g_recover = false
var private g_nsrc = ""
var private g_free_parser : function<(var q : Parser) : void>

// the module's own finalizers of the builtin containers its rule values have: each counts its call and
// frees nothing
[unused_argument(a)]
def private finalize(var a : array<int>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : array<string>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : table<int; int>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : table<string; int>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : array<array<array<int>>>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : array<array<int>>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : table<int; array<int>>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : table<int; table<int; array<int>>>) {
    g_user++
}

//! a value of the module's own type, finalized by the module's `finalize`
struct CcFin {
    data : array<int>
    id : int
}

def finalize(var f : CcFin) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.data)
}

def private make_a() : array<int> {
    var a : array<int>
    a |> push(1)
    return <- a
}

def private make_s() : array<string> {
    var a : array<string>
    a |> push("one")
    return <- a
}

def private make_t() : table<int; int> {
    var a : table<int; int>
    a |> insert(1, 1)
    return <- a
}

def private make_w() : CcFin {
    g_made++
    var f = CcFin(id = 1)
    f.data |> push(1)
    return <- f
}

variant CcVar {
    a : array<int>
    i : int
}

def private make_b() : array<array<int>> {
    var b : array<array<int>>
    b |> emplace(make_a())
    return <- b
}

def private make_m() : table<string; array<int>> {
    var m : table<string; array<int>>
    m |> emplace("one", make_a())
    return <- m
}

def private make_u() : tuple<array<int>; int> {
    var u : tuple<array<int>; int>
    u._0 <- make_a()
    return <- u
}

def private make_v() : CcVar {
    var v : CcVar
    var a <- make_a()
    unsafe {
        v.a <- a
    }
    return <- v
}

def private make_d() : array<int>[2] {
    var d : array<int>[2]
    d[1] <- make_a()
    return <- d
}

def private make_e() : array<CcFin> {
    var e : array<CcFin>
    e |> emplace(make_w())
    return <- e
}

def private make_f() : tuple<CcFin; int> {
    var f : tuple<CcFin; int>
    f._0 <- make_w()
    return <- f
}

//! structs without a `finalize` of their own, whose generated finalizer would finalize their
//! container fields by the finalizers above
struct CcSc {
    a : array<int>
}

struct CcSt {
    t : table<int; int>
}

struct CcSu {
    u : tuple<array<int>; int>
}

struct CcSv {
    v : CcVar
}

struct CcSd {
    d : array<int>[2]
}

struct CcSo {
    s : CcSc
    n : int
}

//! three levels of structs without a finalize of their own
struct CcSn {
    w : CcSo
    a : array<int>
}

//! a variant whose active member is a struct the driver walks, or an int
variant CcVs {
    s : CcSc
    i : int
}

//! structs the language's lookup does not answer as walkable - a field with a `finalize` of its own,
//! an iterator field - deleted as they were: the generated finalizer runs the module's finalize of
//! the container field
struct CcSf {
    w : CcFin
    a : array<int>
}

struct CcSi {
    i : iterator<int>
    a : array<int>
}

//! structs that are not safe to delete - a lambda field, a raw pointer field - never dropped
struct CcSl {
    l : lambda<() : int>
    a : array<int>
}

struct CcSp {
    p : CcSc?
    a : array<int>
}

struct CcSs {
    s : string
    a : array<int>
}

//! a field the language does not delete: its buffer stays allocated after the drop
struct CcSk {
    @do_not_delete k : array<int>
    a : array<int>
}

variant CcVar2 {
    a : array<int>
    t : table<int; int>
    i : int
}

variant CcVu {
    i : int
    u : CcFin
}

def private make_sc() : CcSc {
    var x : CcSc
    x.a <- make_a()
    return <- x
}

def private make_st() : CcSt {
    var x : CcSt
    x.t <- make_t()
    return <- x
}

def private make_su() : CcSu {
    var x : CcSu
    x.u <- make_u()
    return <- x
}

def private make_sv() : CcSv {
    var x : CcSv
    x.v <- make_v()
    return <- x
}

def private make_sd() : CcSd {
    var x : CcSd
    x.d <- make_d()
    return <- x
}

def private make_so() : CcSo {
    var x : CcSo
    x.s <- make_sc()
    return <- x
}

def private make_sn() : CcSn => <- CcSn(w <- make_so(), a <- make_a())

//! `k` picks the active member: 1 the struct, 2 the int
def private make_vs(k : int) : CcVs {
    var x : CcVs
    if (k == 1) {
        var s <- make_sc()
        unsafe {
            x.s <- s
        }
    } else {
        unsafe {
            set_variant_index(x, 1)
            x.i = 7
        }
    }
    return <- x
}

def private make_sf() : CcSf => <- CcSf(w <- make_w(), a <- make_a())

def private make_si() : CcSi {
    var n <- make_a()
    var g <- generator<int> capture(<- n) {
        yield length(n)
        return false
    }
    return <- CcSi(i <- g, a <- make_a())
}

def private make_sl() : CcSl {
    var n <- make_a()
    var l <- @capture(<- n) () : int {
        return length(n)
    }
    return <- CcSl(l <- l, a <- make_a())
}

def private make_sp() : CcSp => <- CcSp(p = new CcSc(), a <- make_a())

def private make_ss() : CcSs => <- CcSs(s = "s", a <- make_a())

def private make_sk() : CcSk => <- CcSk(k <- make_a(), a <- make_a())

def private make_lsc() : array<CcSc> {
    var x : array<CcSc>
    x |> emplace(make_sc())
    return <- x
}

def private make_msc() : table<int; CcSc> {
    var x : table<int; CcSc>
    x |> emplace(1, make_sc())
    return <- x
}

def private make_osc() : tuple<CcSc; int> {
    var x : tuple<CcSc; int>
    x._0 <- make_sc()
    return <- x
}

def private make_tsi() : table<string; int> {
    var x : table<string; int>
    x |> insert("one", 1)
    return <- x
}

def private make_aaa() : array<array<array<int>>> {
    var x : array<array<array<int>>>
    x |> emplace(make_b())
    return <- x
}

def private make_tta() : table<int; table<int; array<int>>> {
    var x : table<int; table<int; array<int>>>
    var y : table<int; array<int>>
    y |> emplace(1, make_a())
    x |> emplace(1, y)
    return <- x
}

def private make_ut() : tuple<table<int; int>; int> {
    var x : tuple<table<int; int>; int>
    x._0 <- make_t()
    return <- x
}

//! `k` picks the active member: 0 none assigned, 1 the table, 2 the int
def private make_v2(k : int) : CcVar2 {
    var x : CcVar2
    if (k == 1) {
        var t <- make_t()
        unsafe {
            set_variant_index(x, 1)
            x.t <- t
        }
    } elif (k == 2) {
        unsafe {
            set_variant_index(x, 2)
            x.i = 12345
        }
    }
    return <- x
}

def private make_d23() : array<int>[2][3] {
    var x : array<int>[2][3]
    x[0][0] <- make_a()
    x[1][2] <- make_a()
    return <- x
}

def private make_r() : array<int> {
    var x : array<int>
    x |> reserve(1000)
    return <- x
}

def private make_g() : array<int> {
    var x : array<int>
    x |> resize(20000)
    return <- x
}

def private make_tf() : table<int; CcFin> {
    var x : table<int; CcFin>
    x |> emplace(1, make_w())
    return <- x
}

def private make_vu() : CcVu {
    var x : CcVu
    var w <- make_w()
    unsafe {
        set_variant_index(x, 1)
        x.u <- w
    }
    return <- x
}

//! the default message, or with `g_recover` the refused token taken as `;`
[unused_argument(p, r, expected)]
def private cc_hook(p : Parser; r : bison_parser::BisonRefusal; expected : block<() : array<int>>) : bison_parser::BisonAnswer =>
    g_recover ? bison_parser::BisonAnswer(kind = ';') : bison_parser::BisonAnswer()

// `;` reads a named value, `+` moves a named value into its action and on, `!` `#` `*` take four values
// unnamed and accept, panic or refuse, `-` refuses from an action whose result is an array
[bison(tokens = CcTok, lexer = cc_lex, on_error = cc_hook)]
def cc_calc(var p : Parser) : int {
    rule("top", "a ';'") <| $(x : array<int>) => length(x)
    rule("top", "s ';'") <| $(x : array<string>) => length(x)
    rule("top", "t ';'") <| $(x : table<int; int>) => length(x)
    rule("top", "w ';'") <| $(x : CcFin) => length(x.data)
    rule("top", "a s t w '!'") <| $(x : array<int>; y : array<string>; z : table<int; int>; f : CcFin) => 1
    rule("top", "a s t w '#'") <| $(x : array<int>; y : array<string>; z : table<int; int>; f : CcFin) : int {
        panic("boom")
    }
    rule("top", "a s t w '*'") <| $(x : array<int>; y : array<string>; z : table<int; int>; f : CcFin) : int {
        bison_refuse(p, "refused")
        return 0
    }
    rule("top", "g ';'") <| $(x : array<int>) => length(x)
    rule("top", "'n'") <| $() => cc_nested(0)
    rule("g", "a '-'") <| $(var x : array<int>) : array<int> {
        bison_refuse(p, "minus")
        return <- x
    }
    rule("a", "'a'") <| $() => make_a()
    rule("a", "a '+'") <| $(var x : array<int>) : array<int> {
        x |> push(2)
        return <- x
    }
    rule("s", "'s'") <| $() => make_s()
    rule("s", "s '+'") <| $(var x : array<string>) : array<string> {
        x |> push("two")
        return <- x
    }
    rule("t", "'t'") <| $() => make_t()
    rule("t", "t '+'") <| $(var x : table<int; int>) : table<int; int> {
        x |> insert(2, 2)
        return <- x
    }
    rule("w", "'w'") <| $() => make_w()
    rule("w", "w '+'") <| $(var x : CcFin) : CcFin {
        x.data |> push(2)
        return <- x
    }
}

// values whose containers sit one level down - elements of an array or a table, members of a
// tuple, a variant or a fixed array - and the module's struct inside an array and a tuple: `;` reads
// one named, `+` moves an array of arrays on, `!` takes all seven unnamed, `n` runs a nested parse
[bison(tokens = CcTok, lexer = cc_lex)]
def cc_deep(var p : Parser) : int {
    rule("top", "b ';'") <| $(x : array<array<int>>) => length(x)
    rule("top", "m ';'") <| $(x : table<string; array<int>>) => length(x)
    rule("top", "u ';'") <| $(x : tuple<array<int>; int>) => length(x._0)
    rule("top", "v ';'") <| $(x : CcVar) => x is a ? 1 : 0
    rule("top", "d ';'") <| $(x : array<int>[2]) => length(x[1])
    rule("top", "e ';'") <| $(x : array<CcFin>) => length(x)
    rule("top", "f ';'") <| $(x : tuple<CcFin; int>) => length(x._0.data)
    rule("top", "b m u v d e f '!'") <| $(b : array<array<int>>; m : table<string; array<int>>; u : tuple<array<int>; int>;
                                          v : CcVar; d : array<int>[2]; e : array<CcFin>; f : tuple<CcFin; int>) => 1
    rule("top", "'n'") <| $() => cc_nested(1)
    rule("b", "'b'") <| $() => make_b()
    rule("b", "b '+'") <| $(var x : array<array<int>>) : array<array<int>> {
        x |> emplace(make_a())
        return <- x
    }
    rule("m", "'m'") <| $() => make_m()
    rule("u", "'u'") <| $() => make_u()
    rule("v", "'v'") <| $() => make_v()
    rule("d", "'d'") <| $() => make_d()
    rule("e", "'e'") <| $() => make_e()
    rule("f", "'f'") <| $() => make_f()
}

// the shapes `cc_deep` has no symbol for: `a` a string-keyed table, `b` three levels of arrays, `c` a
// table of tables, `d` a tuple holding a table, `e` `f` `g` a variant with its table, its int or
// nothing assigned, `h` array<int>[2][3], `i` `j` an array moved and cloned on by `+`, `k` an array
// reserved only, `l` a large one, `m` a table of the module's struct, `o` a variant holding it; `!` `#`
// `*` take twelve unnamed and accept, panic or refuse, `n` runs a nested parse
[bison(tokens = CcTok, lexer = cc_lex2, on_error = cc_hook)]
def cc_rows(var p : Parser) : int {
    rule("top", "a ';'") <| $(x : table<string; int>) => length(x)
    rule("top", "b ';'") <| $(x : array<array<array<int>>>) => length(x)
    rule("top", "c ';'") <| $(x : table<int; table<int; array<int>>>) => length(x)
    rule("top", "d ';'") <| $(x : tuple<table<int; int>; int>) => length(x._0)
    rule("top", "e ';'") <| $(x : CcVar2) => x is t ? 1 : 0
    rule("top", "f ';'") <| $(x : CcVar2) => x is i ? 1 : 0
    rule("top", "g ';'") <| $(x : CcVar2) => x is a ? 1 : 0
    rule("top", "h ';'") <| $(x : array<int>[2][3]) => length(x[1][2])
    rule("top", "i ';'") <| $(x : array<int>) => length(x)
    rule("top", "j ';'") <| $(x : array<int>) => length(x)
    rule("top", "k ';'") <| $(x : array<int>) => length(x)
    rule("top", "l ';'") <| $(x : array<int>) => !empty(x) ? 1 : 0
    rule("top", "m ';'") <| $(x : table<int; CcFin>) => length(x)
    rule("top", "o ';'") <| $(x : CcVu) => x is u ? 1 : 0
    rule("top", "a b c d e f g h k l m o '!'") <| $(a : table<string; int>; b : array<array<array<int>>>;
                                                    c : table<int; table<int; array<int>>>; d : tuple<table<int; int>; int>;
                                                    e : CcVar2; f : CcVar2; g : CcVar2; h : array<int>[2][3]; k : array<int>;
                                                    l : array<int>; m : table<int; CcFin>; o : CcVu) => 1
    rule("top", "a b c d e f g h k l m o '#'") <| $(a : table<string; int>; b : array<array<array<int>>>;
                                                    c : table<int; table<int; array<int>>>; d : tuple<table<int; int>; int>;
                                                    e : CcVar2; f : CcVar2; g : CcVar2; h : array<int>[2][3]; k : array<int>;
                                                    l : array<int>; m : table<int; CcFin>; o : CcVu) : int {
        panic("boom")
    }
    rule("top", "a b c d e f g h k l m o '*'") <| $(a : table<string; int>; b : array<array<array<int>>>;
                                                    c : table<int; table<int; array<int>>>; d : tuple<table<int; int>; int>;
                                                    e : CcVar2; f : CcVar2; g : CcVar2; h : array<int>[2][3]; k : array<int>;
                                                    l : array<int>; m : table<int; CcFin>; o : CcVu) : int {
        bison_refuse(p, "refused")
        return 0
    }
    rule("top", "'n'") <| $() => cc_nested(2)
    rule("a", "'a'") <| $() => make_tsi()
    rule("b", "'b'") <| $() => make_aaa()
    rule("c", "'c'") <| $() => make_tta()
    rule("d", "'d'") <| $() => make_ut()
    rule("e", "'e'") <| $() => make_v2(1)
    rule("f", "'f'") <| $() => make_v2(2)
    rule("g", "'g'") <| $() => make_v2(0)
    rule("h", "'h'") <| $() => make_d23()
    rule("i", "'i'") <| $() => make_a()
    rule("i", "i '+'") <| $(var x : array<int>) : array<int> {
        var y <- x
        y |> push(2)
        return <- y
    }
    rule("j", "'j'") <| $() => make_a()
    rule("j", "j '+'") <| $(var x : array<int>) : array<int> {
        var y := x
        y |> push(2)
        return <- y
    }
    rule("k", "'k'") <| $() => make_r()
    rule("l", "'l'") <| $() => make_g()
    rule("m", "'m'") <| $() => make_tf()
    rule("o", "'o'") <| $() => make_vu()
}

// struct values: a letter `A`..`O` reads one named, `+` moves one on, `!` `#` `*` take twelve unnamed
// and accept, panic or refuse, `H` holds a `@do_not_delete` field, `P` `Q` a variant holding a struct
// or an int, `A x` moves a field out in the action, `y` clones a struct on, `R` `U` `V` `W` the shapes
// the walk leaves (a field with a finalize of its own, an iterator, a lambda, a raw pointer), `n` runs a
// nested parse
[bison(tokens = CcTok, lexer = cc_lex2, on_error = cc_hook)]
def cc_struct(var p : Parser) : int {
    rule("top", "A ';'") <| $(x : CcSc) => length(x.a)
    rule("top", "B ';'") <| $(x : CcSt) => length(x.t)
    rule("top", "C ';'") <| $(x : CcSu) => length(x.u._0)
    rule("top", "D ';'") <| $(x : CcSv) => x.v is a ? 1 : 0
    rule("top", "E ';'") <| $(x : CcSd) => length(x.d[1])
    rule("top", "F ';'") <| $(x : CcSo) => length(x.s.a)
    rule("top", "G ';'") <| $(x : CcSn) => length(x.w.s.a)
    rule("top", "P ';'") <| $(x : CcVs) => x is s ? 1 : 0
    rule("top", "Q ';'") <| $(x : CcVs) => x is i ? 1 : 0
    rule("top", "A 'x'") <| $(var x : CcSc) : int {
        var y <- x.a
        let n = length(y)
        builtin::finalize(y)
        return n
    }
    rule("top", "R ';'") <| $(x : CcSf) => length(x.w.data)
    rule("top", "U ';'") <| $(x : CcSi) => length(x.a)
    rule("top", "V ';'") <| $(x : CcSl) => length(x.a)
    rule("top", "W ';'") <| $(x : CcSp) => length(x.a)
    rule("top", "H ';'") <| $(x : CcSk) => length(x.k)
    rule("top", "I ';'") <| $(x : CcSs) => length(x.a)
    rule("top", "K ';'") <| $(x : CcSc) => length(x.a)
    rule("top", "L ';'") <| $(x : array<CcSc>) => length(x)
    rule("top", "M ';'") <| $(x : table<int; CcSc>) => length(x)
    rule("top", "O ';'") <| $(x : tuple<CcSc; int>) => length(x._0.a)
    rule("top", "A B C D E F G I K L M O '!'") <| $(a : CcSc; b : CcSt; c : CcSu; d : CcSv; e : CcSd; f : CcSo; g : CcSn;
                                                    i : CcSs; k : CcSc; l : array<CcSc>; m : table<int; CcSc>; o : tuple<CcSc; int>) => 1
    rule("top", "A B C D E F G I K L M O '#'") <| $(a : CcSc; b : CcSt; c : CcSu; d : CcSv; e : CcSd; f : CcSo; g : CcSn;
                                                    i : CcSs; k : CcSc; l : array<CcSc>; m : table<int; CcSc>; o : tuple<CcSc; int>) : int {
        panic("boom")
    }
    rule("top", "A B C D E F G I K L M O '*'") <| $(a : CcSc; b : CcSt; c : CcSu; d : CcSv; e : CcSd; f : CcSo; g : CcSn;
                                                    i : CcSs; k : CcSc; l : array<CcSc>; m : table<int; CcSc>; o : tuple<CcSc; int>) : int {
        bison_refuse(p, "refused")
        return 0
    }
    rule("top", "'n'") <| $() => cc_nested(3)
    rule("A", "'A'") <| $() => make_sc()
    rule("A", "A '+'") <| $(var x : CcSc) : CcSc {
        x.a |> push(2)
        return <- x
    }
    rule("A", "A 'y'") <| $(x : CcSc) : CcSc {
        var y := x
        y.a |> push(2)
        return <- y
    }
    rule("B", "'B'") <| $() => make_st()
    rule("C", "'C'") <| $() => make_su()
    rule("D", "'D'") <| $() => make_sv()
    rule("E", "'E'") <| $() => make_sd()
    rule("F", "'F'") <| $() => make_so()
    rule("F", "F '+'") <| $(var x : CcSo) : CcSo {
        x.s.a |> push(2)
        return <- x
    }
    rule("G", "'G'") <| $() => make_sn()
    rule("P", "'P'") <| $() => make_vs(1)
    rule("Q", "'Q'") <| $() => make_vs(2)
    rule("R", "'R'") <| $() => make_sf()
    rule("U", "'U'") <| $() => make_si()
    rule("V", "'V'") <| $() => make_sl()
    rule("W", "'W'") <| $() => make_sp()
    rule("H", "'H'") <| $() => make_sk()
    rule("I", "'I'") <| $() => make_ss()
    rule("K", "'K'") <| $() => CcSc()
    rule("L", "'L'") <| $() => make_lsc()
    rule("L", "L '+'") <| $(var x : array<CcSc>) : array<CcSc> {
        x |> emplace(make_sc())
        return <- x
    }
    rule("M", "'M'") <| $() => make_msc()
    rule("O", "'O'") <| $() => make_osc()
}

//! a nested parse of `g_nsrc` by the grammar the outer parse runs, inside its action: 1 when it
//! accepted, 0 when it was refused, which leaves its values on the nested context's stacks
def private cc_nested(grammar : int) : int {
    var q : Parser
    parser_open(q, g_nsrc, "")
    let v = cc_run_grammar(q, grammar)
    let accepted = !q.failed && v >= 0
    invoke(g_free_parser, q)
    return accepted ? 1 : 0
}

//! the function that frees a parser, outside this module's container finalizers
def cc_set_parser_free(f : function<(var q : Parser) : void>) {
    g_free_parser = f
}

//! a parse over `p` by grammar `grammar`: 0 `cc_calc`, 1 `cc_deep`, 2 `cc_rows`, 3 `cc_struct`
def private cc_run_grammar(var p : Parser; grammar : int) : int {
    if (grammar == 1) {
        return cc_deep(p)
    } elif (grammar == 2) {
        return cc_rows(p)
    } elif (grammar == 3) {
        return cc_struct(p)
    }
    return cc_calc(p)
}

//! `src` parsed over `p` by grammar `grammar` (`cc_run_grammar`); `mend` takes a refused token as
//! `;`, `nsrc` is the input of a nested parse: its value and the error text, or `panic` with the
//! context released
def cc_parse(var p : Parser; src : string; mend : bool; grammar : int; nsrc : string) : string {
    g_recover = mend
    g_nsrc = nsrc
    parser_open(p, src, "")
    var v = -1
    var text = ""
    try {
        v = cc_run_grammar(p, grammar)
        text = p.failed ? "{v} {p.err}" : "{v}"
    } recover {
        cc_release()
        text = "panic"
    }
    g_recover = false
    return text
}

//! every grammar's parse context released
def cc_release() {
    cc_calc_release()
    cc_deep_release()
    cc_rows_release()
    cc_struct_release()
}

//! the calls of the module's container finalizers, the `CcFin` values made, and the ones finalized
def cc_counts() : int3 => int3(g_user, g_made, g_fin)
