options gen2
options indenting = 4
options strict_smart_pointers = true

module bison_parser shared public

require bison/lalr
require flex/flex public
require daslib/strings_boost
require daslib/rtti
require daslib/apply
require bison/bison_walk public

// What a `[bison]` parser runs on: the `Parser` it takes, and the helpers its generated driver
// calls - a stack's growth, the token kind's terminal, the expected set, the error text.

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

//! The operation counters a `[bison(counters = true)]` driver adds up in its context's `counts`,
//! indexed by `int(BisonCount.<name>)`; `total` is the counter count.
enum BisonCount {
    turns                   //!< loop turns
    defred_reads            //!< `defred[top]` reads: at an empty cell or at an unknown kind
    defaulted_reads         //!< `no_read[top]` reads, turns with no token held
    lexer_calls             //!< calls of the lexer
    action_reads            //!< ACTION cell reads
    shifts
    reductions
    free_units              //!< reductions with no read, write or call: the goto only
    action_calls            //!< calls of a production's action function
    goto_reads              //!< GOTO cell reads
    dispatch_tests          //!< tests of the production number on a reduce's way to its work
    state_writes            //!< state stack: entries written at the top, by a shift or a goto
    token_writes            //!< token stack: the shifted token written in its slot
    token_reads             //!< token stack: a token an action takes, moved out of its slot
    value_reads             //!< value stacks: a value a reduce takes from its slot, moved out or passed in place
    value_writes            //!< value stacks: a reduce's value written in its slot
    saved_writes            //!< read-time states kept on a reduce below the read
    stack_grows             //!< slot writes past a stack's length, which grow it
    refusals                //!< refusals of the held token
    accepts
    ends_before             //!< with `end_before = true`, parses that accepted with the end of input standing for a held token; one that refuses after it counts a refusal only
    room_resets             //!< entries into the shared guard's cold path of a shift or a reduce, each growing a stack
    total
}

//! The counters' array in a `[bison(counters = true)]` context, one entry per `BisonCount` but `total`.
typedef BisonCounts = int64[22]

//! The finalization of slot `i` of `stack` for an action argument the action does not name: a
//! value of a type that cannot be copied and whose `delete` frees only what it owns is moved out,
//! so the slot holds a default, and deleted; any other value is not touched and the call is empty.
[arch(at="../ARCHITECTURE_STACKS.md#value-drops"), unused_argument(stack, i)]
def bison_drop_slot(var stack : array<auto(T)>; i : int) {
    static_if (!typeinfo can_copy(type<T>) && typeinfo is_safe_to_delete(type<T>)) {
        var gone <- stack[i]
        bison_drop_value(gone)
    }
}

//! The finalization of a rule value the driver drops, walked by its type: a dynamic array, a table
//! (its values), a fixed array, a tuple, a variant, or a struct `typeinfo is_pod_delete` holds for -
//! daslang's own finalizer lookup finds none but the generated one, for it and every struct inside
//! it, and nothing inside is an iterator, a lambda or a pointer the delete would free - has each
//! member that needs a delete dropped the same way and an array's or a table's buffer freed by the
//! builtin free, so no `finalize` the grammar's module defines for a builtin container is called at
//! any depth; a value of any other type goes through `delete`, which calls the `finalize` its type has.
[arch(at="../ARCHITECTURE_STACKS.md#value-drops")]
def bison_drop_value(var value : auto(T)&) {
    static_if (typeinfo is_dim(type<T>)) {
        static_if (typeinfo need_delete(value[0])) {
            for (e in value) {
                bison_parser::bison_drop_value(e)
            }
        }
    } static_elif (typeinfo is_array(type<T>)) {
        static_if (typeinfo need_delete(value[0])) {
            for (e in value) {
                bison_parser::bison_drop_value(e)
            }
        }
        unsafe(__builtin_array_free(value, typeinfo sizeof(value[0])))
    } static_elif (typeinfo is_table(type<T>)) {
        bison_parser::bison_drop_table(value)
    } static_elif (typeinfo is_tuple(type<T>) || typeinfo is_variant(type<T>)) {
        apply(value) $(name, field) {
            static_if (typeinfo need_delete(field)) {
                bison_parser::bison_drop_value(field)
            }
        }
    } static_elif (typeinfo is_struct(type<T>) && typeinfo is_pod_delete(type<T>)) {
        typeinfo bison_walk::bison_field_drops(value)
        memzero(value)
    } static_elif (typeinfo need_delete(type<T>)) {
        delete value
    }
}

//! A table rule value dropped by `bison_drop_value`: its values walked, its buffer freed by the
//! builtin free; a key is a value no delete reaches.
[arch(at="../ARCHITECTURE_STACKS.md#value-drops")]
def bison_drop_table(var value : table<auto(K); auto(V)>) {
    static_if (typeinfo need_delete(type<V>)) {
        for (v in values(value)) {
            bison_parser::bison_drop_value(v)
        }
    }
    unsafe(__builtin_table_free(value, typeinfo sizeof(type<K>), typeinfo sizeof(type<V>)))
}

//! A slot write's cold path: `stack` grown so slot `i` exists - to its capacity when the slot is
//! within it, which allocates nothing, else to twice its length at least. The driver writes a
//! stack's slot in place and calls this only when the slot is past the length.
[arch(at="../ARCHITECTURE_STACKS.md#stack-tops"), cold_path]
def bison_grow(var stack : array<auto>; i : int) {
    let cap = capacity(stack)
    let twice = 2 * length(stack)
    stack |> resize(i < cap ? cap : (i < twice ? twice : i + 1))
}

//! A context's stack freed when the context is dropped: the values the driver finalizes go with it;
//! of any other element type only the buffer goes.
[arch(at="../ARCHITECTURE_STACKS.md#value-drops"), cold_path]
def bison_free_stack(var stack : array<auto(T)>) {
    static_if (!typeinfo can_copy(type<T>) && typeinfo is_safe_to_delete(type<T>)) {
        bison_parser::bison_drop_value(stack)
    } else {
        stack |> clear()
        unsafe(builtin::finalize(stack))
    }
}

//! The panic a `recover` caught raised again with its text: `panic` ends the text it raises with a
//! line break, which the caught text already has.
[arch(at="../ARCHITECTURE_STACKS.md#macro-stacks"), cold_path]
def bison_panic_again() {
    let text = clone_string(this_context().last_exception)
    panic(ends_with(text, "\n") ? slice(text, 0, length(text) - 1) : text)
}

//! A context's refusal record freed when the context is dropped.
[arch(at="../ARCHITECTURE_STACKS.md#value-drops"), cold_path]
def bison_free_refusal(var r : BisonRefusal) {
    delete r
}

//! The terminal of token kind `kind` through the kind map, -2 for a kind the grammar does not know.
def bison_terminal(kind_terms : array<int>; kind : int) : int =>
    kind >= 0 && kind < length(kind_terms) ? kind_terms[kind] : -2

//! The expected terminals of a refused token, from the stack it was read on (`states[0 .. low)`
//! and `saved[0 .. nsaved)`) and the emitted tables: `action`, `goto_nt`, the left-hand side and length per
//! production, the table sizes.
[arch(at="../ARCHITECTURE.md#driver"), cold_path]
def bison_expected(action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                   states : array<int>; low : int; saved : array<int>; nsaved : int) : array<int> {
    var inscope at_read <- bison_read_stack(states, low, saved, nsaved)
    return <- lr_expected(action, goto_nt, lhs, len, nterms, nrules, at_read)
}

//! The state stack a token was read on: `states[0 .. low)`, then `saved[0 .. nsaved)` last kept first.
def bison_read_stack(states : array<int>; low : int; saved : array<int>; nsaved : int) : array<int> {
    var at_read : array<int>
    at_read |> reserve(low + nsaved)
    for (i in range(low)) {
        at_read |> push(states[i])
    }
    for (k in range(nsaved)) {
        at_read |> push(saved[nsaved - 1 - k])
    }
    return <- at_read
}

//! The action of `state` on terminal `term` through the emitted tables: `lr_action`, the cell's
//! action or the state's default reduce.
[arch(at="../ARCHITECTURE.md#default-reductions")]
def bison_action(action, defred : array<int>; no_default : table<int>; nterms, state, term : int) : int =>
    lr_action(action, defred, no_default, nterms, state, term)

//! With `end_before = true`, whether the end of input is taken from the stack the held token was
//! read on (`states[0 .. low)` and `saved[0 .. nsaved)`): `lr_takes_at_read`, walked over `probe`.
[arch(at="../ARCHITECTURE_ERRORS.md#end-before")]
def bison_takes_end(action, goto_nt, lhs, len : array<int>; nterms, nrules : int; states : array<int>; low : int;
                    saved : array<int>; nsaved : int; var probe : array<int>; eof : int) : bool =>
    lr_takes_at_read(action, goto_nt, lhs, len, nterms, nrules, states, low, saved, nsaved, probe, eof)

//! The set of `cells`: an emitted `no_default`, which the macro writes as the array of its cells.
def bison_cell_set(cells : array<int>) : table<int> {
    var out : table<int>
    for (c in cells) {
        out |> insert(c)
    }
    return <- out
}

//! The `n` cells of an int table `bison_pack_ints` packed into `chunks`: decimal cells, each ended by
//! `,`, and `zN` a run of N cells of `fill`; a chunk ends at a cell's end, so the chunks read in turn.
[arch(at="../ARCHITECTURE_MACRO.md#compile-time-tables")]
def bison_int_table(n, fill : int; chunks : array<string>) : array<int> {
    var out : array<int>
    out |> reserve(n)
    for (packed in chunks) {
        peek_data(packed) $(bytes) {
            let len = length(bytes)
            var i = 0
            while (i < len) {
                let run = int(bytes[i]) == 'z'
                i += run ? 1 : 0
                let neg = int(bytes[i]) == '-'
                i += neg ? 1 : 0
                var v = 0
                while (int(bytes[i]) != ',') {
                    v = v * 10 + (int(bytes[i]) - '0')
                    i++
                }
                i++
                if (!run) {
                    out |> push(neg ? -v : v)
                    continue
                }
                for (_ in range(v)) {
                    out |> push(fill)
                }
            }
        }
    }
    return <- out
}

//! The lexer refused its input: its error is the parser's.
[cold_path]
def bison_lexer_failed(var p : auto) {
    p.failed = true
    p.err = p.lexer.err
    p.line = p.lexer.line
    p.col = p.lexer.col
}

//! The grammar's name of terminal `term`: `token kind N` for -2, a kind the grammar does not know -
//! read from `kind_names`, the names the macro emits once per kind, so a refusal builds no string;
//! built only for a kind past them.
[arch(at="../ARCHITECTURE_ERRORS.md#macro-errors")]
def bison_term_name(p : auto; names, kind_names : array<string>; term : int) : string =>
    bison_parser::bison_term_name_of(p.lexer.tok.kind, names, kind_names, term)

//! `bison_term_name` with the held token's kind `kind` in place of the parser: a function of this module,
//! not a generic instance in the grammar's module, so the names it calls are this module's
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver")]
def bison_term_name_of(kind : int; names, kind_names : array<string>; term : int) : string {
    return names[term] if (term >= 0)
    return kind >= 0 && kind < length(kind_names) ? kind_names[kind] : bison_kind_name(kind)
}

//! The name of a token kind the grammar does not know: `token kind N`.
[cold_path]
def bison_kind_name(kind : int) : string => "token kind {kind}"

//! The default message's text: `unexpected TOKEN, expected one of: a, b, c`.
[cold_path]
def bison_default_text(p : auto; names, kind_names : array<string>; term : int; expected : array<int>) : string =>
    bison_parser::bison_default_text_of(p.lexer.tok.kind, names, kind_names, term, expected)

//! `bison_default_text` with the held token's kind `kind` in place of the parser; its locals are freed by
//! this module's `finalize`, never by one of the grammar's module
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver"), cold_path]
def bison_default_text_of(kind : int; names, kind_names : array<string>; term : int; expected : array<int>) : string {
    var inscope wanted <- [for (x in expected); names[x]]
    return "unexpected {bison_term_name_of(kind, names, kind_names, term)}, expected one of: {join(wanted, ", ")}"
}

//! The default message's text for `term`, its expected set read from the stack the token was read
//! on (`bison_expected`) and freed here.
[cold_path]
def bison_default_text_at_read(p : auto; names, kind_names : array<string>; term : int;
                               action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                               states : array<int>; low : int; saved : array<int>; nsaved : int) : string =>
    bison_parser::bison_default_text_at_read_of(p.lexer.tok.kind, names, kind_names, term, action, goto_nt, lhs, len,
                                                nterms, nrules, states, low, saved, nsaved)

//! `bison_default_text_at_read` with the held token's kind `kind` in place of the parser; its locals are
//! freed by this module's `finalize`, never by one of the grammar's module
[arch(at="../ARCHITECTURE_MACRO.md#macro-driver"), cold_path]
def bison_default_text_at_read_of(kind : int; names, kind_names : array<string>; term : int;
                                  action, goto_nt, lhs, len : array<int>; nterms, nrules : int;
                                  states : array<int>; low : int; saved : array<int>; nsaved : int) : string {
    var inscope at_read <- bison_read_stack(states, low, saved, nsaved)
    var inscope expected <- lr_expected(action, goto_nt, lhs, len, nterms, nrules, at_read)
    return bison_default_text_of(kind, names, kind_names, term, expected)
}

//! The parse failed with `text` at `line`:`col` in `file` ("" for the lexer's), or with `line` -1 at
//! the refused token - the lexer's position at the end of input: `p.err` is `file:line:col: text`.
[cold_path]
def bison_error_at(var p : auto; at_end : bool; line, col : int; text : string; file : string = "") {
    p.failed = true
    let at_token = line < 0
    p.line = !at_token ? line : (at_end ? p.lexer.line : p.lexer.tok.line)
    p.col = !at_token ? col : (at_end ? p.lexer.col : p.lexer.tok.col)
    let in_file = !at_token && !empty(file) ? file : p.lexer.file
    let place = empty(in_file) ? "" : "{in_file}:"
    p.err = "{place}{p.line}:{p.col}: {text}"
}

//! A symbol's position in the position stack: where its first token starts, and the file that
//! token came from - the lexer's `file` when the token was shifted.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
struct BisonPos {
    line : int
    col : int
    file : string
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
    read_positions : array<int2>    //!< beside `read_states`, each entry's symbol's (line, col); empty unless the hook's grammar keeps read-time positions - `positions = true`, or an action refuses, and never with `positions = false`
    read_files : array<string>      //!< beside `read_positions`, the file each entry's position is in
    takes_end : bool                //!< the end of input is in the expected set: a reduce chain from `read_states` accepts it
}

//! The position (line, col) of the symbol at `depth` of the read-time stack, 0 the top - the symbol
//! the top of `read_states` was entered on, just below the refused token; `int2(-1, -1)` past the
//! stack's symbols, and at every depth when the grammar keeps no read-time positions - no position
//! stack, or `positions = false`, which a hook that calls this still compiles under.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_position_at(r : BisonRefusal; depth : int) : int2 {
    let i = length(r.read_positions) - 1 - depth
    return i >= 1 && depth >= 0 ? r.read_positions[i] : int2(-1, -1)
}

//! The file of the position `bison_position_at(r, depth)` answers; "" where that answers `int2(-1, -1)`.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions")]
def bison_file_at(r : BisonRefusal; depth : int) : string {
    let i = length(r.read_files) - 1 - depth
    return i >= 1 && depth >= 0 ? r.read_files[i] : ""
}

//! The `on_error` hook's answer: the error's text and position, or a terminal the refused token is
//! taken as.
struct BisonAnswer {
    text : string                   //!< the error's text, "" for the default message's
    line : int = -1                 //!< the error's position, -1 for the default message's
    col : int = -1
    file : string                   //!< the file `line` and `col` are in - `bison_file_at` of the symbol they name; "" for the lexer's
    kind : int = -1                 //!< a token kind the refused token is taken as, -1 none
    end_input : bool                //!< take the end of input in place of the refused token, which stays unread
}

//! The refusal the `on_error` hook is handed, written into `r` in place over the emitted tables
//! (`action`, `goto_nt`, the left-hand side and length per production, the table sizes): the state
//! stack now is `states[0 .. top)`; of the expected set it holds only whether the end of input is in
//! it, false at a refusal of the reduce bound, which takes no substitution. Its arrays keep their capacity from one refusal to the next and `names` is copied once.
[arch(at="../ARCHITECTURE_ERRORS.md#error-hook"), cold_path]
def bison_refusal(var r : BisonRefusal; p : auto; names, kind_names : array<string>; term, eof : int; bound : bool;
                  states : array<int>; top, low : int; saved : array<int>; nsaved : int;
                  action, goto_nt, lhs, len : array<int>; nterms, nrules : int) {
    let at_end = term == eof
    r.term = term
    r.eof = eof
    r.name = bison_term_name(p, names, kind_names, term)
    r.line = at_end ? p.lexer.line : p.lexer.tok.line
    r.col = at_end ? p.lexer.col : p.lexer.tok.col
    r.bound = bound
    r.read_states |> clear()
    r.read_states |> reserve(low + nsaved)
    for (i in range(low)) {
        r.read_states |> push(states[i])
    }
    for (k in range(nsaved)) {
        r.read_states |> push(saved[nsaved - 1 - k])
    }
    r.states |> clear()
    r.takes_end = false
    if (!bound) {
        r.states |> push_from(r.read_states)
        r.takes_end = lr_takes_on(action, goto_nt, lhs, len, nterms, nrules, r.states, eof)
        r.states |> clear()
    }
    r.states |> reserve(top)
    for (i in range(top)) {
        r.states |> push(states[i])
    }
    if (length(r.names) != length(names)) {
        r.names := names
    }
    r.read_positions |> clear()
    r.read_files |> clear()
}

//! With the position stack, the refusal's `read_positions`, written in place: the position stack as
//! it stood when the token was read - `at[0 .. low)`, then the positions the reduces since the read
//! removed, kept in `saved[0 .. nsaved)` last removed first.
[arch(at="../ARCHITECTURE_ERRORS.md#stack-positions"), cold_path]
def bison_refusal_at(var r : BisonRefusal; at : array<BisonPos>; low : int; saved : array<BisonPos>; nsaved : int) {
    r.read_positions |> reserve(low + nsaved)
    r.read_files |> reserve(low + nsaved)
    for (i in range(low)) {
        r.read_positions |> push(int2(at[i].line, at[i].col))
        r.read_files |> push(at[i].file)
    }
    for (k in range(nsaved)) {
        let j = nsaved - 1 - k
        r.read_positions |> push(int2(saved[j].line, saved[j].col))
        r.read_files |> push(saved[j].file)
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
//! production's own position when `k` is 0 or past its right-hand side; under `positions = false`,
//! which keeps no position stack, the two-argument form has no position and the `k` form fails the
//! compile. Called only directly in a rule's action, as a statement of its own, which the macro
//! rewrites to `bison`refuse` and a return from the action; anywhere else the compile fails.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), unused_argument(p, text, k)]
def bison_refuse(var p : auto; text : string; k : int = 0) {
    concept_assert(false, "bison_refuse is called only directly in a [bison] rule's action: a helper returns what it found and the action refuses")
}

//! An action refuses the parse with `text` at `line`:`col` - a token argument's position, say; a
//! negative `line` is the production's own position, and no position under `positions = false`.
//! Called only directly in a rule's action.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), unused_argument(p, text, line, col)]
def bison_refuse(var p : auto; text : string; line, col : int) {
    concept_assert(false, "bison_refuse is called only directly in a [bison] rule's action: a helper returns what it found and the action refuses")
}

//! The refusal a `bison_refuse` call of an action is rewritten to: `p.line` -1 marks the position
//! as symbol `k`'s, resolved by `bison_refused` after the action - with no position stack
//! (`positions = false`) left unresolved, the refusal placeless.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison`refuse(var p : auto; text : string; k : int = 0) {
    p.failed = true
    p.err = text
    p.line = -1
    p.col = k
}

//! The refusal at `line`:`col` a `bison_refuse` call of an action is rewritten to; a negative
//! `line` is the production's own position, or no position under `positions = false`.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal")]
def bison`refuse(var p : auto; text : string; line, col : int) {
    p.failed = true
    p.err = text
    p.line = line < 0 ? -1 : line
    p.col = line < 0 ? 0 : col
}

//! A parse that reached its accept with `failed` set - written by hand, not by `bison_refuse` -
//! fails at the end of input: the text written, else `an action marked the parse failed`.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), cold_path]
def bison_failed_at_accept(var p : auto) {
    let text = empty(p.err) ? "an action marked the parse failed" : p.err
    bison_error_at(p, true, -1, -1, text)
}

//! The position of right-hand-side symbol `k` of a reduce whose right-hand side starts at `depth`
//! of the position stack `at`; for `k` 0 or past it the production's position: its first symbol's,
//! with no symbol the held token's (`held`), else the lexer's.
def bison_rhs_at(at : array<BisonPos>; depth, nrhs, k : int; p : auto; held : bool) : BisonPos {
    return at[depth + k - 1] if (k >= 1 && k <= nrhs)
    return at[depth] if (nrhs > 0)
    return BisonPos(line = held ? p.lexer.tok.line : p.lexer.line, col = held ? p.lexer.tok.col : p.lexer.col,
                    file = p.lexer.file)
}

//! An action refused the parse: its position resolved, `p.err` is `file:line:col: text`.
[arch(at="../ARCHITECTURE_ERRORS.md#action-refusal"), cold_path]
def bison_refused(var p : auto; at : array<BisonPos>; depth, nrhs : int; held : bool) {
    var file = p.lexer.file
    if (p.line < 0) {
        let pos = bison_rhs_at(at, depth, nrhs, p.col, p, held)
        p.line = pos.line
        p.col = pos.col
        file = pos.file
    }
    let place = empty(file) ? "" : "{file}:"
    p.err = "{place}{p.line}:{p.col}: {p.err}"
}
