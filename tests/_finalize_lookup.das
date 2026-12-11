options gen2
options indenting = 4

module _finalize_lookup shared public

require bison/bison_macro
require flex/flex_macro
require strings
require _finalize_other

// rule values of structs whose `finalize` daslang's `delete` finds, or does not find, by spellings
// other than one argument of the struct's own type in the grammar's module: a defaulted second
// argument, another module, a typedef alias, a declaration after the grammar, a generic `auto(TT)`,
// an option type, a private one in the struct's module

enum LkTok {
    NUM = 256
}

[flex]
def private lk_lex(var lx : FlexLexer) : bool {
    rule("[a-z;]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ ]+") {
    }
}

var private g_made = 0
var private g_fin = 0

struct LkDflt {
    a : array<float>
    id : int
}

def finalize(var f : LkDflt; k : int = 0) {
    if (f.id != 0) {
        g_fin += 1 + k
    }
    builtin::finalize(f.a)
}

struct LkAlias {
    a : array<float>
    id : int
}

typedef LkAliasT = LkAlias

def finalize(var f : LkAliasT) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.a)
}

struct LkAfter {
    a : array<float>
    id : int
}

struct LkAuto {
    a : array<float>
    id : int
}

def finalize(var f : auto(TT)) {
    static_if (typeinfo is_struct(type<TT>)) {
        if (f.id != 0) {
            g_fin++
        }
        builtin::finalize(f.a)
    }
}

struct LkOpt {
    a : array<float>
    id : int
}

struct LkOpt2 {
    a : array<float>
    id : int
}

def finalize(var f : LkOpt | LkOpt2) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.a)
}

def private made(var a : array<float>) : int {
    g_made++
    a |> push(1.0)
    return 1
}

def private mk_dflt() : LkDflt {
    var x = LkDflt(id = 1)
    made(x.a)
    return <- x
}

def private mk_alias() : LkAlias {
    var x = LkAlias(id = 1)
    made(x.a)
    return <- x
}

def private mk_after() : LkAfter {
    var x = LkAfter(id = 1)
    made(x.a)
    return <- x
}

def private mk_auto() : LkAuto {
    var x = LkAuto(id = 1)
    made(x.a)
    return <- x
}

def private mk_opt() : LkOpt {
    var x = LkOpt(id = 1)
    made(x.a)
    return <- x
}

def private mk_other() : LkOther {
    var x = LkOther(id = 1)
    made(x.a)
    return <- x
}

def private mk_priv() : LkPriv {
    var x = LkPriv(id = 1)
    made(x.a)
    return <- x
}

// `x ;` reads one named value of the struct `x` names
[bison(tokens = LkTok, lexer = lk_lex)]
def lk_calc(var p : Parser) : int {
    rule("top", "d ';'") <| $(x : LkDflt) => length(x.a)
    rule("top", "a ';'") <| $(x : LkAlias) => length(x.a)
    rule("top", "f ';'") <| $(x : LkAfter) => length(x.a)
    rule("top", "g ';'") <| $(x : LkAuto) => length(x.a)
    rule("top", "o ';'") <| $(x : LkOpt) => length(x.a)
    rule("top", "m ';'") <| $(x : LkOther) => length(x.a)
    rule("top", "r ';'") <| $(x : LkPriv) => length(x.a)
    rule("d", "'d'") <| $() => mk_dflt()
    rule("a", "'a'") <| $() => mk_alias()
    rule("f", "'f'") <| $() => mk_after()
    rule("g", "'g'") <| $() => mk_auto()
    rule("o", "'o'") <| $() => mk_opt()
    rule("m", "'m'") <| $() => mk_other()
    rule("r", "'r'") <| $() => mk_priv()
}

def finalize(var f : LkAfter) {
    if (f.id != 0) {
        g_fin++
    }
    builtin::finalize(f.a)
}

//! `src` parsed by `lk_calc` `n` times over the global context after a warm-up parse, released
//! after: the values made, the user `finalize` calls of both modules, the heap left
def lk_run(src : string; n : int) : int3 {
    lk_calc_release()
    var w : Parser
    parser_open(w, src, "")
    lk_calc(w)
    lk_free_parser(w)
    lk_calc_release()
    let m0 = g_made
    let f0 = g_fin + lk_other_fin()
    let h0 = heap_bytes_allocated()
    for (_ in range(n)) {
        var p : Parser
        parser_open(p, src, "")
        lk_calc(p)
        lk_free_parser(p)
    }
    lk_calc_release()
    return int3(g_made - m0, g_fin + lk_other_fin() - f0, int(int64(heap_bytes_allocated()) - int64(h0)))
}
