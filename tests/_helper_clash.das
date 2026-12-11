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
    data : array<float>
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
    return <- ClashFin(data = [1.0], id = 2)
}

//! a struct without a `finalize` of its own: the driver walks it, dropping its field by
//! `bison_parser::bison_drop_value`, never by the module's own spelling
struct ClashBox {
    a : array<int>
}

def private make_box() : ClashBox {
    var b : ClashBox
    b.a |> push(1)
    return <- b
}

// a grammar whose module defines functions spelled like the driver's helpers and the builtins its code
// calls, each with a signature the call matches, and a struct named like one of the package's: `s`
// takes a finalized value or a struct holding an array and never names it, `o` is empty, `-` refuses from its action, `*` marks the
// parse failed by hand
[bison(tokens = ClashTok, lexer = clash_scan)]
def clash_calc(var p : ClashParser) : int {
    prec_left("+")
    rule("s", "f o e") <| $(f : ClashFin; v : int) => v
    rule("s", "g o e") <| $(g : ClashBox; v : int) => v
    rule("o", "")
    rule("e", "e '+' e") <| $(a, b : int) => a + b
    rule("e", "NUM") <| $(t : ClashToken) => t.value
    rule("e", "'-'") <| $() : int {
        bison_refuse(p, "minus")
        return 0
    }
    rule("e", "'*'") <| $() : int {
        p.failed = true
        p.err = "starred"
        return 0
    }
    rule("f", "'#'") <| $() => make_fin()
    rule("g", "'%'") <| $() => make_box()
}

var private g_hooked = 0

//! counts its calls and reads the expected set; the default message
[unused_argument(p, r)]
def private clash_hook(p : ClashParser; r : bison_parser::BisonRefusal; expected : block<() : array<int>>) : bison_parser::BisonAnswer {
    g_hooked++
    var wanted <- invoke(expected)
    g_hooked += capacity(wanted) > 0 ? 1 : 0
    builtin::finalize(wanted)
    return bison_parser::BisonAnswer()
}

// the same module's grammar over the hook, the end of input before a token, a `%nonassoc` cell,
// read-time positions and a reserved context
[bison(tokens = ClashTok, lexer = clash_scan, on_error = clash_hook, end_before = true, positions = true, stack_reserve = 4)]
def clash_hooked(var p : ClashParser) : int {
    prec_nonassoc("<")
    rule("e", "e '<' e") <| $(a, b : int) => a < b ? 1 : 0
    rule("e", "NUM") <| $(t : ClashToken) => t.value
}

struct private BisonPos {
    line : int
}

struct private BisonRefusal {
    term : int
}

struct private BisonAnswer {
    kind : int
}

struct private BisonCounts {
    shifts : int
}

[unused_argument(stack, i)]
def private bison_drop_slot(var stack : array<ClashFin>; i : int) {
    g_user++
}

[unused_argument(value)]
def private bison_drop_value(var value : ClashFin) {
    g_user++
}

[unused_argument(value)]
def private bison_drop_value(var value : array<int>) {
    g_user++
}

[unused_argument(value)]
def private bison_drop_table(var value : table<int; ClashFin>) {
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

def private bison_lexer_failed(var p : ClashParser) {
    g_user++
    p.failed = true
}

[unused_argument(at_end, line, col, text, file)]
def private bison_error_at(var p : ClashParser; at_end : bool; line, col : int; text : string; file : string = "") {
    g_user++
    p.failed = true
}

[unused_argument(p, names, kind_names, term, action, goto_nt, lhs, len, nterms, nrules, states, low, saved, nsaved)]
def private bison_default_text_at_read(p : ClashParser; names, kind_names : array<string>; term : int;
                                       action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                                       states : array<int>; low : int; saved : array<int>; nsaved : int) : string {
    g_user++
    return "?"
}

[unused_argument(r, p, names, kind_names, term, eof, bound, states, top, low, saved, nsaved, action, goto_nt, lhs, len, nterms, nrules)]
def private bison_refusal(var r : bison_parser::BisonRefusal; p : ClashParser; names, kind_names : array<string>; term, eof : int; bound : bool;
                          states : array<int>; top, low : int; saved : array<int>; nsaved : int;
                          action, goto_nt, lhs, len : array<int>; nterms, nrules : int) {
    g_user++
}

[unused_argument(at, depth, nrhs, k, p, held)]
def private bison_rhs_at(at : array<bison_parser::BisonPos>; depth, nrhs, k : int; p : ClashParser; held : bool) : bison_parser::BisonPos {
    g_user++
    return bison_parser::BisonPos()
}

[unused_argument(at, depth, nrhs, held)]
def private bison_refused(var p : ClashParser; at : array<bison_parser::BisonPos>; depth, nrhs : int; held : bool) {
    g_user++
    p.failed = true
}

def private bison_failed_at_accept(var p : ClashParser) {
    g_user++
    p.failed = true
}

[unused_argument(p, names, kind_names, term)]
def private bison_term_name(p : ClashParser; names, kind_names : array<string>; term : int) : string {
    g_user++
    return "?"
}

// the helpers with no generic argument: a same-signature function makes a bare call ambiguous

[unused_argument(kind_terms, kind)]
def private bison_terminal(kind_terms : array<int>; kind : int) : int {
    g_user++
    return -2
}

[unused_argument(action, goto_nt, lhs, len, nterms, nrules, states, low, saved, nsaved)]
def private bison_expected(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                           states : array<int>; low : int; saved : array<int>; nsaved : int) : array<int> {
    g_user++
    var none : array<int>
    return <- none
}

[unused_argument(n, fill, chunks)]
def private bison_int_table(n, fill : int; chunks : array<string>) : array<int> {
    g_user++
    var none : array<int>
    return <- none
}

[unused_argument(cells)]
def private bison_cell_set(cells : array<int>) : table<int> {
    g_user++
    var none : table<int>
    return <- none
}

[unused_argument(action, defred, no_default, nterms, state, term)]
def private bison_action(action, defred : array<int>; no_default : table<int>; nterms, state, term : int) : int {
    g_user++
    return 0
}

[unused_argument(action, goto_nt, lhs, len, nterms, nrules, states, low, saved, nsaved, probe, eof)]
def private bison_takes_end(action, goto_nt, lhs, len : array<int>; nterms, nrules : int; states : array<int>; low : int;
                            saved : array<int>; nsaved : int; var probe : array<int>; eof : int) : bool {
    g_user++
    return false
}

[unused_argument(kind_terms, eof, ans)]
def private bison_substitute(kind_terms : array<int>; eof : int; ans : bison_parser::BisonAnswer) : int {
    g_user++
    return -1
}

[unused_argument(r, at, low, saved, nsaved)]
def private bison_refusal_at(var r : bison_parser::BisonRefusal; at : array<bison_parser::BisonPos>; low : int; saved : array<bison_parser::BisonPos>; nsaved : int) {
    g_user++
}

[unused_argument(r)]
def private bison_free_refusal(var r : bison_parser::BisonRefusal) {
    g_user++
}

def private bison_panic_again() {
    g_user++
}

// builtins the generated code calls, with signatures its calls match

[unused_argument(a)]
def private length(a : array<int>) : int {
    g_user++
    return 0
}

[unused_argument(a)]
def private empty(a : array<int>) : bool {
    g_user++
    return true
}

[unused_argument(a, n)]
def private reserve(var a : array<int>; n : int) {
    g_user++
}

[unused_argument(t, k)]
def private key_exists(t : table<int>; k : int) : bool {
    g_user++
    return false
}

[unused_argument(a)]
def private finalize(var a : array<int>) {
    g_user++
}

[unused_argument(a)]
def private finalize(var a : array<ClashFin>) {
    g_user++
}

def private to_array_move(var a : string[1]) : array<string> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : string[2]) : array<string> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : string[3]) : array<string> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : string[4]) : array<string> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[2]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[3]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[4]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[5]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[6]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[7]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

def private to_array_move(var a : int[8]) : array<int> {
    g_user++
    return <- [for (x in a); x]
}

//! `src` parsed by `clash_calc`: its value, or on a failure the value and the error text
def clash_run(src : string) : string {
    var p : ClashParser
    p.lexer.src = src
    let v = clash_calc(p)
    return p.failed ? "{v} {p.err}" : "{v}"
}

//! `src` parsed by `clash_hooked`: its value, or on a failure the value and the error text; the
//! value left pending is shown after `|`
def clash_hooked_run(src : string) : string {
    var p : ClashParser
    p.lexer.src = src
    let v = clash_hooked(p)
    return p.failed ? "{v} {p.err}" : "{v} | {p.pending}"
}

//! the finalized values made, the ones finalized, and the calls of the module's own helpers
def clash_counts() : int3 => int3(g_made, g_fin, g_user)

//! the calls of `clash_hook`, and of the expected sets it read that were not empty
def clash_hook_calls() : int => g_hooked
