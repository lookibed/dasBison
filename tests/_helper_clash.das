options gen2
options indenting = 4

module _helper_clash shared public

require bison/bison_macro
require strings

//! a hand lexer's token: the fields the driver reads
struct ClashToken {
    kind : int
    line : int
    col : int
    value : int
}

//! a hand lexer over a string: one digit or one byte per token, blanks skipped, `!` refused
struct ClashLexer {
    src : string
    pos : int
    line : int
    col : int
    tok : ClashToken
    failed : bool
    err : string
    file : string
}

struct ClashParser : ParserStatus {
    lexer : ClashLexer
}

enum ClashTok {
    NUM = 256
}

def private clash_scan(var lx : ClashLexer) : bool {
    var c = -1
    peek_data(lx.src) $(d) {
        while (lx.pos < length(d) && int(d[lx.pos]) == ' ') {
            lx.pos++
        }
        c = lx.pos < length(d) ? int(d[lx.pos]) : -1
    }
    return false if (c < 0)
    if (c == '!') {
        lx.failed = true
        lx.err = "bad byte"
        return false
    }
    lx.tok = ClashToken(kind = is_number(c) ? int(ClashTok.NUM) : c, line = 1, col = lx.pos + 1, value = c - '0')
    lx.pos++
    return true
}

struct ClashFin {
    data : array<int>
    id : int
}

var private g_made = 0
var private g_fin = 0
var private g_user = 0
var private g_depth = 0

def finalize(var f : ClashFin) {
    if (f.id != 0) {
        g_fin++
    }
    delete f.data
}

//! a finalized value; the outermost one is made inside a nested parse of `# 4`
def private make_fin() : ClashFin {
    g_made++
    if (g_depth == 0) {
        g_depth++
        var q : ClashParser
        q.lexer.src = "# 4"
        let v = clash_calc(q)
        if (q.failed || v != 4) {
            panic("nested: {v} {q.err}")
        }
        g_depth--
    }
    return <- ClashFin(data = [1], id = 2)
}

// a grammar whose module defines functions spelled like the driver's helpers, each with a signature
// the generated call matches: `s` takes a finalized value and never names it
[bison(tokens = ClashTok, lexer = clash_scan)]
def clash_calc(var p : ClashParser) : int {
    prec_left("+")
    rule("s", "f e") <| $(f : ClashFin; v : int) => v
    rule("e", "e '+' e") <| $(a, b : int) => a + b
    rule("e", "NUM") <| $(t : ClashToken) => t.value
    rule("f", "'#'") <| $() => make_fin()
}

[unused_argument(stack, i)]
def private bison_drop_slot(var stack : array<ClashFin>; i : int) {
    g_user++
}

def private bison_grow(var stack : array<int>; i : int) {
    g_user++
    stack |> resize(i + 1)
}

[unused_argument(stack)]
def private bison_free_stack(var stack : array<ClashFin>) {
    g_user++
}

def private bison_terminal(kind_terms : array<int>; kind : int) : int {
    g_user++
    return kind >= 0 && kind < length(kind_terms) ? kind_terms[kind] : -2
}

def private bison_lexer_failed(var p : ClashParser) {
    g_user++
    p.failed = true
}

[unused_argument(at_end, line, col, text, file)]
def private bison_error_at(var p : ClashParser; at_end : bool; line, col : int; text : string; file : string = "") {
    g_user++
    p.failed = true
}

[unused_argument(p, names, kind_names, term)]
def private bison_term_name(p : ClashParser; names, kind_names : array<string>; term : int) : string {
    g_user++
    return "?"
}

//! `src` parsed by `clash_calc`: its value, or on a failure the value and the error text
def clash_run(src : string) : string {
    var p : ClashParser
    p.lexer.src = src
    let v = clash_calc(p)
    return p.failed ? "{v} {p.err}" : "{v}"
}

//! the finalized values made, the ones finalized, and the calls of the module's own helpers
def clash_counts() : int3 => int3(g_made, g_fin, g_user)
