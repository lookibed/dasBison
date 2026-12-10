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
    rule("top", "'n'") <| $() => cc_nested(false)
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
    rule("top", "'n'") <| $() => cc_nested(true)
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

//! a nested parse of `g_nsrc` by the grammar the outer parse runs, inside its action: 1 when it
//! accepted, 0 when it was refused, which leaves its values on the nested context's stacks
def private cc_nested(deep : bool) : int {
    var q : Parser
    parser_open(q, g_nsrc, "")
    let v = deep ? cc_deep(q) : cc_calc(q)
    let accepted = !q.failed && v >= 0
    invoke(g_free_parser, q)
    return accepted ? 1 : 0
}

//! the function that frees a parser, outside this module's container finalizers
def cc_set_parser_free(f : function<(var q : Parser) : void>) {
    g_free_parser = f
}

//! `src` parsed over `p` by `cc_deep` with `deep`, else by `cc_calc`; `mend` takes a refused token as
//! `;`, `nsrc` is the input of a nested parse: its value and the error text, or `panic` with the
//! context released
def cc_parse(var p : Parser; src : string; mend, deep : bool; nsrc : string) : string {
    g_recover = mend
    g_nsrc = nsrc
    parser_open(p, src, "")
    var v = -1
    var text = ""
    try {
        v = deep ? cc_deep(p) : cc_calc(p)
        text = p.failed ? "{v} {p.err}" : "{v}"
    } recover {
        cc_release()
        text = "panic"
    }
    g_recover = false
    return text
}

//! both grammars' parse contexts released
def cc_release() {
    cc_calc_release()
    cc_deep_release()
}

//! the calls of the module's container finalizers, the `CcFin` values made, and the ones finalized
def cc_counts() : int3 => int3(g_user, g_made, g_fin)
