options gen2
options indenting = 4
options strict_smart_pointers = true

module bison_parser shared public

require bison/lalr
require flex/flex public
require daslib/strings_boost

// What a `[bison]` parser runs on: the `Parser` it takes, and the helpers its generated driver
// calls - the value stack's pop, the token kind's terminal, the expected set, the error text.

//! Where and why a parse failed: the fields every parser struct holds beside its `lexer`.
struct ParserStatus {
    failed : bool
    err : string            //!< `file:line:col: unexpected TOKEN, expected one of: a, b`
    line : int              //!< where the refused token starts; the lexer's position at the end
    col : int
    pending : bool          //!< the last parse stopped before `lexer.tok`, unread: the next parse begins with it
}

//! The parser over a dasFlex lexer.
struct Parser : ParserStatus {
    lexer : FlexLexer
}

//! Open `src` for parsing: the lexer over it, no error.
def parser_open(var p : Parser; src : string; file : string = "") {
    flex_open(p.lexer, src, file)
    p.failed = false
    p.err = ""
    p.line = 0
    p.col = 0
    p.pending = false
}

//! The text of token `t` from the input of `lx`.
def text(lx : FlexLexer; t : FlexToken) : string {
    return t.text if (!empty(t.text))
    return slice(lx.bytes, t.start, t.start + t.len)
}

//! The top value of a value stack, moved out and popped.
def bison_pop(var stack : array<auto(TT)>) : TT -const -& {
    var top <- stack[length(stack) - 1]
    stack |> pop()
    return <- top
}

//! The terminal of token kind `kind` through the kind map, -2 for a kind the grammar does not know.
def bison_terminal(kind_terms : array<int>; kind : int) : int =>
    kind >= 0 && kind < length(kind_terms) ? kind_terms[kind] : -2

//! The expected terminals of a refused token, from the stack it was read on (`states[0 .. low)`
//! and `saved`) and the emitted tables: `action`, `goto_nt`, the left-hand side and length per
//! production, the table sizes.
[arch(at="../ARCHITECTURE.md#driver")]
def bison_expected(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                   states : array<int>; low : int; saved : array<int>) : array<int> {
    var inscope at_read <- lr_stack_at_read(states, low, saved)
    return <- lr_expected(action, goto_nt, lhs, len, nterms, nrules, at_read)
}

//! The action of `state` on terminal `term` through the emitted tables: `lr_action`, the cell's
//! action or the state's default reduce.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def bison_action(action, defred : array<int>; no_default : table<int>; nterms, state, term : int) : int =>
    lr_action(action, defred, no_default, nterms, state, term)

//! The action a driver holding no token takes in `state` without reading one: `lr_no_read_action`,
//! the default reduce of a defaulted state below the reduce bound, else 0.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def bison_no_read_action(defaulted : array<bool>; defred : array<int>; state : int; held : bool; reduces : int) : int =>
    lr_no_read_action(defaulted, defred, state, held, reduces)

//! The production a reduce action `act` of the emitted tables reduces by (`reduce_prod`).
def bison_reduce_prod(act : int) : int => reduce_prod(act)

//! The set of `cells`: an emitted `no_default`, which the macro writes as the array of its cells.
def bison_cell_set(cells : array<int>) : table<int> {
    var out : table<int>
    for (c in cells) {
        out |> insert(c)
    }
    return <- out
}

//! Before a reduce cuts the state stack to `depth`: the states the token was read on that the cut
//! removes go to `saved` (`lr_keep_popped`).
def bison_keep_popped(states : array<int>; var low : int&; var saved : array<int>; depth : int) {
    lr_keep_popped(states, low, saved, depth)
}

//! The lexer refused its input: its error is the parser's.
def bison_lexer_failed(var p : auto) {
    p.failed = true
    p.err = p.lexer.err
    p.line = p.lexer.line
    p.col = p.lexer.col
}

//! The grammar's name of terminal `term`: `token kind N` for -2, a kind the grammar does not know.
def bison_term_name(p : auto; names : array<string>; term : int) : string =>
    term >= 0 ? names[term] : "token kind {p.lexer.tok.kind}"

//! The parser refused terminal `term` (`eof` at the end of input, -2 for a kind the grammar does
//! not know): `file:line:col: unexpected TOKEN, expected one of: a, b, c`.
def bison_syntax_error(var p : auto; names : array<string>; term, eof : int;
                       expected : array<int>) {
    bison_error_at(p, term == eof, -1, -1, bison_default_text(p, names, term, expected))
}

//! The default message's text: `unexpected TOKEN, expected one of: a, b, c`.
def bison_default_text(p : auto; names : array<string>; term : int; expected : array<int>) : string {
    let want = join([for (x in expected); names[x]], ", ")
    return "unexpected {bison_term_name(p, names, term)}, expected one of: {want}"
}

//! The parse failed with `text` at `line`:`col`, or with `line` -1 at the refused token - the
//! lexer's position at the end of input: `p.err` is `file:line:col: text`.
def bison_error_at(var p : auto; at_end : bool; line, col : int; text : string) {
    p.failed = true
    let at_token = line < 0
    p.line = !at_token ? line : (at_end ? p.lexer.line : p.lexer.tok.line)
    p.col = !at_token ? col : (at_end ? p.lexer.col : p.lexer.tok.col)
    let place = empty(p.lexer.file) ? "" : "{p.lexer.file}:"
    p.err = "{place}{p.line}:{p.col}: {text}"
}

//! What the `on_error` hook is handed about the token the driver refused.
struct BisonRefusal {
    term : int                      //!< the refused terminal: `eof` at the end of input, -2 for a kind the grammar does not know
    eof : int                       //!< the end of input's terminal
    name : string                   //!< the refused token's name in the default message
    line : int                      //!< the default message's position: the token's, the lexer's at the end of input
    col : int
    bound : bool                    //!< the reduce bound refused the token, not a cell
    read_states : array<int>        //!< the state stack the token was read on
    states : array<int>             //!< the state stack now, past the reduces taken on the token
    names : array<string>           //!< every terminal's name, indexed by terminal
    read_positions : array<int2>    //!< beside `read_states`, each entry's symbol's (line, col); empty without the position stack
    takes_end : bool                //!< the end of input is in the expected set: a reduce chain from `read_states` accepts it
}

//! The position (line, col) of the symbol at `depth` of the read-time stack, 0 the top - the symbol
//! the top of `read_states` was entered on, just below the refused token; `int2(-1, -1)` past the
//! stack's symbols or without the position stack.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_position_at(r : BisonRefusal; depth : int) : int2 {
    let i = length(r.read_positions) - 1 - depth
    return i >= 1 && depth >= 0 ? r.read_positions[i] : int2(-1, -1)
}

//! The `on_error` hook's answer: the error's text and position, or a terminal the refused token is
//! taken as.
struct BisonAnswer {
    text : string                   //!< the error's text, "" for the default message's
    line : int = -1                 //!< the error's position, -1 for the default message's
    col : int = -1
    kind : int = -1                 //!< a token kind the refused token is taken as, -1 none
    end_input : bool                //!< take the end of input in place of the refused token, which stays unread
}

//! The refusal the `on_error` hook is handed, written into `r` in place over the emitted tables
//! (`action`, `goto_nt`, the left-hand side and length per production, the table sizes): the state
//! stack now is `states[0 .. top)`; of the expected set it holds only whether the end of input is in
//! it. Its arrays keep their capacity from one refusal to the next and `names` is copied once.
[arch(at="../ARCHITECTURE_ERRORS.md#error-hook")]
def bison_refusal(var r : BisonRefusal; p : auto; names : array<string>; term, eof : int; bound : bool;
                  states : array<int>; top, low : int; saved : array<int>;
                  action, goto_nt, lhs, len : array<int>; nterms, nrules : int) {
    let at_end = term == eof
    r.term = term
    r.eof = eof
    r.name = bison_term_name(p, names, term)
    r.line = at_end ? p.lexer.line : p.lexer.tok.line
    r.col = at_end ? p.lexer.col : p.lexer.tok.col
    r.bound = bound
    r.read_states |> clear()
    for (i in range(low)) {
        r.read_states |> push(states[i])
    }
    for (k in range(length(saved))) {
        r.read_states |> push(saved[length(saved) - 1 - k])
    }
    r.states |> clear()
    r.states |> push_from(r.read_states)
    r.takes_end = lr_takes_on(action, goto_nt, lhs, len, nterms, nrules, r.states, eof)
    r.states |> clear()
    for (i in range(top)) {
        r.states |> push(states[i])
    }
    if (length(r.names) != length(names)) {
        r.names := names
    }
    r.read_positions |> clear()
}

//! With the position stack, the refusal's `read_positions`: the position stack as it stood when the
//! token was read (`bison_at_read`), written in place.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_refusal_at(var r : BisonRefusal; at : array<int2>; low : int; saved : array<int2>) {
    for (i in range(low)) {
        r.read_positions |> push(at[i])
    }
    for (k in range(length(saved))) {
        r.read_positions |> push(saved[length(saved) - 1 - k])
    }
}

//! The terminal the hook's answer substitutes for the refused token: `eof` for the end of input,
//! the kind's terminal, or -1 for none or a kind the grammar does not know.
[arch(at="../ARCHITECTURE_ERRORS.md#error-hook")]
def bison_substitute(kind_terms : array<int>; eof : int; ans : BisonAnswer) : int {
    return eof if (ans.end_input)
    return -1 if (ans.kind < 0)
    let k = bison_terminal(kind_terms, ans.kind)
    return k >= 0 ? k : -1
}

//! An action refuses the parse, bison's `YYERROR`: the parse stops with `text` at the position of
//! the reduced production's right-hand-side symbol `k`, counted from 1 as bison's `@k`, or at the
//! production's own position when `k` is 0 or past its right-hand side. Called only directly in a
//! rule's action, which the macro rewrites to `bison`refuse`; anywhere else the compile fails.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), unused_argument(p, text, k)]
def bison_refuse(var p : auto; text : string; k : int = 0) {
    concept_assert(false, "bison_refuse is called only directly in a [bison] rule's action: a helper returns what it found and the action refuses")
}

//! An action refuses the parse with `text` at `line`:`col` - a token argument's position, say; a
//! negative `line` is the production's own position. Called only directly in a rule's action.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), unused_argument(p, text, line, col)]
def bison_refuse(var p : auto; text : string; line, col : int) {
    concept_assert(false, "bison_refuse is called only directly in a [bison] rule's action: a helper returns what it found and the action refuses")
}

//! The refusal a `bison_refuse` call of an action is rewritten to: `p.line` -1 marks the position
//! as symbol `k`'s, resolved by `bison_refused` after the action.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison`refuse(var p : auto; text : string; k : int = 0) {
    p.failed = true
    p.err = text
    p.line = -1
    p.col = k
}

//! The refusal at `line`:`col` a `bison_refuse` call of an action is rewritten to; a negative
//! `line` is the production's own position.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison`refuse(var p : auto; text : string; line, col : int) {
    p.failed = true
    p.err = text
    p.line = line < 0 ? -1 : line
    p.col = line < 0 ? 0 : col
}

//! A parse that reached its accept with `failed` set - written by hand, not by `bison_refuse` -
//! fails at the end of input: the text written, else `an action marked the parse failed`.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison_failed_at_accept(var p : auto) {
    let text = empty(p.err) ? "an action marked the parse failed" : p.err
    bison_error_at(p, true, -1, -1, text)
}

//! The position of right-hand-side symbol `k` of a reduce whose right-hand side starts at `depth`
//! of the position stack `at`; for `k` 0 or past it the production's position: its first symbol's,
//! with no symbol the held token's (`held`), else the lexer's.
def bison_rhs_at(at : array<int2>; depth, nrhs, k : int; p : auto; held : bool) : int2 {
    return at[depth + k - 1] if (k >= 1 && k <= nrhs)
    return at[depth] if (nrhs > 0)
    return held ? int2(p.lexer.tok.line, p.lexer.tok.col) : int2(p.lexer.line, p.lexer.col)
}

//! After a reduce: the left-hand side's position replaces the right-hand side's.
def bison_reduce_at(var at : array<int2>; depth, nrhs : int; p : auto; held : bool) {
    let pos = bison_rhs_at(at, depth, nrhs, 0, p, held)
    at |> resize(depth)
    at |> push(pos)
}

//! Before a reduce cuts the position stack to `depth`: the positions the token was read on that the
//! cut removes go to `saved`, as `bison_keep_popped` does for the states.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_keep_popped_at(at : array<int2>; low : int; var saved : array<int2>; depth : int) {
    var i = low
    while (i > depth) {
        i--
        saved |> push(at[i])
    }
}

//! The position stack as it stood when the current token was read: `at[0 .. low)`, then the
//! positions `bison_keep_popped_at` saved, in stack order.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_at_read(at : array<int2>; low : int; saved : array<int2>) : array<int2> {
    var out : array<int2>
    out |> reserve(low + length(saved))
    for (i in range(low)) {
        out |> push(at[i])
    }
    for (k in range(length(saved))) {
        out |> push(saved[length(saved) - 1 - k])
    }
    return <- out
}

//! The read-time positions of a driver that keeps no position stack: none.
def bison_no_positions() : array<int2> {
    var out : array<int2>
    return <- out
}

//! An action refused the parse: its position resolved, `p.err` is `file:line:col: text`.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison_refused(var p : auto; at : array<int2>; depth, nrhs : int; held : bool) {
    if (p.line < 0) {
        let pos = bison_rhs_at(at, depth, nrhs, p.col, p, held)
        p.line = pos.x
        p.col = pos.y
    }
    let place = empty(p.lexer.file) ? "" : "{p.lexer.file}:"
    p.err = "{place}{p.line}:{p.col}: {p.err}"
}
