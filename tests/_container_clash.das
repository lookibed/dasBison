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
    rule("[astw;+!#*-]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ ]+") {
    }
}

var private g_user = 0
var private g_made = 0
var private g_fin = 0
var private g_recover = false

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

//! `src` parsed by `cc_calc` over `p`, `mend` taking a refused token as `;`: its value and the
//! error text, or `panic` with the context released
def cc_parse(var p : Parser; src : string; mend : bool) : string {
    g_recover = mend
    parser_open(p, src, "")
    var v = -1
    var text = ""
    try {
        v = cc_calc(p)
        text = p.failed ? "{v} {p.err}" : "{v}"
    } recover {
        cc_calc_release()
        text = "panic"
    }
    g_recover = false
    return text
}

//! the parse context released
def cc_release() {
    cc_calc_release()
}

//! the calls of the module's container finalizers, the `CcFin` values made, and the ones finalized
def cc_counts() : int3 => int3(g_user, g_made, g_fin)
