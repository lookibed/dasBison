# dasBison architecture: how the `[bison]` driver fails

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the errors of
the driver `ARCHITECTURE_MACRO.md#macro-driver` describes - a refused token, an action that refuses
the parse, and the `on_error` hook that words a refusal. The core's `lr_parse` runs no actions and
calls no hook, so all three are the `[bison]` driver's alone.

## Parse errors {#macro-errors}

A refused token - a zero cell, a kind the grammar does not know, the reduce bound - stops the
parse: `p.failed` is set, `p.line` / `p.col` are the token's position (the lexer's at the end of
input), the function returns a default-initialized value of its result type, and `p.err` is

    file:line:col: unexpected TOKEN, expected one of: a, b, c

with `file:` left out when the lexer has no file name. `TOKEN` and the expected names are the
grammar's: an enum member's name, a quoted character as written, `end of input`; an unknown kind
reads `token kind N`, a name the macro emits once per kind of the token enum (`bison`kind_names`), so
naming a refused token builds no string. The expected set is `lr_parse`'s (`ARCHITECTURE.md#driver`): every terminal some reduce
chain from the state stack the refused token was read on ends in a shift or accept for - the
driver keeps the read-time states its reduces remove - computed by `bison_expected` from the
emitted tables, so it is exact and in terminal order. daslang frees no array a call returns into
another call's argument list, so the default message's helper, `bison_default_text_at_read`,
holds the read-time stack and the expected set in `inscope` locals of its own, and a refused parse
leaves the heap as an accepted one does (`test_refusal_frees_expected`). An `on_error` hook (`#error-hook`) words the
refusal instead, and may move it. A lexer error is the parser's
error as the lexer worded it. A grammar error - an unknown name, a bad right-hand side, an action
whose arguments do not match its values - fails the compile at the rule's line; a grammar that
names no token fails it at its first rule, since the kind map would have no entry.

## An action refuses the parse {#action-refusal}

`bison_refuse(p, text)`, `bison_refuse(p, text, k)` and `bison_refuse(p, text, line, col)` are
bison's `YYERROR` without error recovery: the action marks the parse failed and leaves at once - no
statement after the call runs, in a nested `if` or loop of the action as well - and the driver stops
the parse before it writes the action's result in its slot. It then writes neither the goto state nor
a position, runs no other action,
calls neither the lexer nor the `reclassify` hook, and returns the default value with `p.failed`
set, `p.line` / `p.col` the refusal's position and `p.err` `file:line:col: text`. The reduces of
default states before it, under `most` and `consistent`, have run with their actions, as before any
refusal (`ARCHITECTURE_MACRO.md#macro-driver`).

The position is the action's choice. With `line, col` it is that position - an argument token's
`line` and `col`, typically. With `k` it is the position of the `k`-th symbol of the production's
right-hand side, counted from 1 (bison's `@k`). Without either, or with `k` 0 or past the
right-hand side, it is the production's position: its first symbol's, and for an empty production
the held token's, or the lexer's when no token is held or the held one is the end of input. A
symbol's position is the position of its first token; an empty rule's is the one just given. This
is bison's `YYLLOC_DEFAULT` with positions as points, not ranges: bison gives an empty rule the end
of the symbol before it, which the lexer contract does not carry, so the next token's start stands
in for it.

Under `positions = false` the driver keeps no position stack (`#stack-positions`), so a refusal has
only the place it names: with `line, col` and `line` 0 or more that position in the lexer's file;
without either, or with a negative `line`, no place - `p.err` is the text alone and `p.line` /
`p.col` are -1 (`test_positions_false_drops_stack`); with positions a negative `line` is the
production's position (`test_action_refusal_clamp`). The `k` form, which only the stack answers,
fails the compile at the call under `positions = false`, positional or named.

Actions read positions through the tokens they take as arguments (a named token's `line` and `col`);
a rule's value or a quoted character carries none, which is what `k` reaches. `k` reads the position
stack (`#stack-positions`), which the driver keeps whenever some action of the grammar calls
`bison_refuse` and the annotation does not say `positions = false`: the macro finds the call in the
action's body before inference (`block_refuses`), by its name, in nested blocks too. The macro puts
a return after each call (`action_leave`): bare in an action without a value, else of a
default-initialized value of the action's result type - the declared one, or, when the action
declares none, the type of a never-called copy of the action without those returns, so the
action's own type is not read while it is inferred. The return leaves only the function it is in, so
a call in a block, lambda, generator or match arm nested in the action, or a call that is not a
statement in a block's list of the action - an argument, a returned value, a call in a `finally` -
fails the compile at the call. A call with named arguments is found and renamed as a positional
one. A statement after an unconditional call in an action without a value never runs, and the lint
reports it as `LINT001` unreachable code; in an action with a value the return sits in a block of
its own, which the lint does not look past. A refusing action's reduce tests `p.failed` after the call and
answers before the write of the result (`make_reduce`), so its value is never written. Once some
action calls it, every reduce function answers whether its action refused - `p.failed` for a
refusing action's, `false` for every other - and the driver follows each call of a reduce-table
entry with one `if (invoke(...))` test of that answer, whose branch is `bison_refused`. A grammar
no action of which calls it gets neither the stack nor a test, so its driver is the one without
the feature. The macro renames each call it found to `bison`refuse`, the
function that refuses; `bison_refuse` itself is a `concept_assert`, so a call anywhere else - a
helper the action calls - fails the compile at that call, and a refusal the check would not see
cannot be written. A helper that finds the reason returns it, and the action refuses. An action
that writes `p.failed` itself is not checked after it: the parse goes on, and at the accept - one
test per parse - a parse with `failed` set returns the default value with `p.err`
`file:line:col: text` at the end of input, `text` the one written or `an action marked the parse
failed`. With the feature, the hot loop gains the position stack's work unless `positions = false`
drops it, and each reduce that calls a reduce function one test of its answer.

## The `on_error` hook {#error-hook}

`[bison(on_error = fn)]` names `def fn(p : P; r : BisonRefusal; expected : block<() : array<int>>)
: BisonAnswer`, `P` the parser type; the driver calls it on every token it refuses - a zero cell, a
kind the grammar does not know, the reduce bound - in place of writing the default message. Not on
a lexer error, whose text is the lexer's, nor after an action's refusal, whose text is the
action's. The text a production parser gives - clang's `expected ';' after expression` - depends on
the construct being parsed and on the language, so the driver hands over the facts and the hook
words them.

`r` holds the refused terminal (`term`, `eof` the end of input, -2 an unknown kind) and its name in
the default message, the default position (the token's; the lexer's at the end of input), whether
the reduce bound refused it, every terminal's name, and two state stacks: `read_states`, the stack
the token was read on (`lr_stack_at_read`, the one the expected set is computed from), and `states`,
the stack now. They differ when the token was reduced on before a state refused it - under `most`
in a state with a default, under every mode on a cell; the read-time stack shows the construct the
token ended. `read_positions` are the positions of the read-time stack's symbols when the driver
keeps them (`#stack-positions`). The token itself, its text and anything the lexer keeps are
`p.lexer`'s.
`expected` computes the expected set, the default message's, only when the hook invokes it: a
walk per terminal, each over its own copy of the read-time stack. Of that set the record holds
`takes_end` alone - whether the end of input is in it, one walk over one copy - because the
end-of-input answer is how a hook ends a construct read out of a longer stream, and a parser that
does so refuses the token after every construct, on input that parses: a hook that tests
`takes_end` first and answers `end_input` pays one walk there, never the set.

The record is the parse context's (`ARCHITECTURE_STACKS.md#macro-stacks`), not a fresh value per
refusal: `bison_refusal` writes it in place - the two state stacks and the positions refilled into
arrays that keep their capacity, `names` copied on the context's first refusal only, the
`takes_end` walk made on the `states` array before it is refilled - so a parser that refuses the
token after every construct allocates nothing for the record once its context is warm
(`test_refusal_record_reused`). The hook gets it by reference; a hook that keeps any of it past its
return copies what it keeps, since the next refusal rewrites it.

At a refusal of the reduce bound `takes_end` is false and no walk runs, since the bound takes no
substitution (`test_takes_end_at_bound`). When the bound refuses the end of input, false is the
walk's own answer: the end of input's reduce chain from the read-time stack is the cycle the driver
ran, through the same cells, and a cycle or an empty cell answers false. When it refuses another
token the end of input may be in the expected set, and a hook that needs it asks `expected`.

The answer is a text, with `""` the default message's; a position, `line` -1 the default one; and
optionally a terminal to take in place of the refused token: `end_input` the end of input, or
`kind` a token kind. A substitution is taken when the state the token was refused in acts on it
and the reduce bound did not refuse: with `end_input` the driver goes on with the end of input
held and never calls the lexer again, so a parse that accepts returns its root and leaves the
refused token in `p.lexer.tok`, unread past; with `kind` the token takes that kind, as the `reclassify` hook's kind does,
and is shifted as it. A substitution the state does not act on is not taken, and the refusal is
reported with the hook's text and position. A taken substitution is followed by a reduce, a shift
or the accept, so between two shifts there are at most `LR_MAX_REDUCES` of them, and at the bound
none is taken: a hook that answers a substitution on every refusal cannot loop. A substitution the
state takes stands for the refused token until it is shifted: when a state refuses it after
reduces, the hook is not called again - once per refused token - and the error is the default
message of the ORIGINAL token at its position, its kind restored, with the read-time expected set,
so most, consistent and accepting agree. An end-of-input substitution that reaches the accept sets
`p.pending`: the token stays in `p.lexer.tok`, and the next parse on that parser begins with it
instead of calling the lexer, which is how a parser reading one construct out of a longer stream
reads the next; a caller that takes the token itself clears `pending` first.

Without the argument the refusal is the one call of `bison_error_at` with `bison_default_text_at_read`: the hook adds
nothing to the driver, and with it nothing outside the refusal's branch.

## A parse that ends before a token {#end-before}

A parser that reads one construct out of a longer stream meets the token after the construct, which
the construct's last state cannot take. With `[bison(end_before = true)]` the driver ends the parse
there itself: when the held token's cell is zero - not the reduce bound, no substitution standing
for an earlier token, the token not the end of input - and the end of input is in the token's
expected set, the end of input stands in for the token exactly as a hook's `end_input` answer would
(`#error-hook`): the parse goes on with it, and a parse that accepts sets `p.pending` and leaves the
token in `p.lexer.tok`, unread past, where the caller finds where the construct stopped. A state
that then cannot take the end of input fails the parse with the default message at the original
token - its kind restored, its position, the expected set of the stack it was read on - with a hook
and without one, as an `end_input` answer the state does not act on fails it
(`test_end_before_refused_after_end`). `end_before` is a hook that answers `end_input` on
`takes_end`: a refusal after the substitution is worded by the driver's default text at the
original token and the hook is not called; a hook that wants to word that refusal does not use
`end_before`. The same message ends a parse whose read-time stack takes
the end of input but whose current top, reached by the default reductions the token triggered,
does not (`test_end_before_refused_at_top`). No refusal record is built, the hook is not called
and no name is looked up: input that parses refuses nothing. With `counters`, `ends_before` counts
the parses that accept after the end of input stood in for a token; a parse that refuses after
the substitution counts one refusal and no end.

After the substitution no token is held - the held terminal is the end of input - so an empty rule
reduced, or an action refusing, on the substituted end takes the lexer's position, past the held
token, as after a hook's `end_input` answer (`#stack-positions`, `test_end_before_empty_rule_at`).

The decision is the tables', by `lr_takes`'s rule - the end of input's reduce chain from the stack
the token was read on ends in a shift or the accept - and `lr_takes_at_read` walks that stack where
it lies (`states[0 .. low)` and `saved`), writing the gotos of the reduces that cut into it into the
context's `probe` array, which keeps its capacity: no copy of the stack, and no allocation once the
context is warm. `test_takes_at_read_is_lr_takes` holds the walk equal to `lr_takes` on every
read-time stack of the repo's grammars. A token whose expected set lacks the end of input is a real
error and is refused as before, with the hook and the identical record; so is every token without
the argument. A driver without the argument has no `probe`, no walk and no end mark; the
`kind_names` table its refusals pass, and the absence of `saved_at` in a grammar without a hook
that reads positions, are every driver's (`#macro-errors`, `#stack-positions`), not this
argument's.

## Positions of the stack's symbols {#stack-positions}

The driver keeps a position stack - a `BisonPos` (line, col and file) per state-stack entry, the
start state's `(0, 0, "")` - when some action calls `bison_refuse` and the annotation does not say
`positions = false`, or when it says `positions = true`; otherwise it keeps none, writes no position
per shift or reduce, and its driver is the one without the feature. The drop is opt-in: only
`positions = false` drops the stack, which is how a grammar whose refusals name their places, or
need none, stops paying for it (`test_positions_false_drops_stack`); the macro never infers it from
the shape of the refusals, so a grammar that refuses only at explicit places and gives no argument
keeps the stack. A shift writes the token's position in its slot, with the lexer's `file` at that
shift - the file of the token just read, which is the one shifted, since the driver holds one token
- so a position names the file it is in, and a refusal at a symbol prints that symbol's file, not
the lexer's latest (`test_refusal_file_of_symbol`). The file is a string pointer copied into the
slot: the shift stays one store of one entry and allocates nothing. A position the action passes
explicitly, `bison_refuse(p, text, line, col)`, and the default message at the refused token or the
end of input name the lexer's current file, which is the refused token's. A reduce replaces the
right-hand side's positions with the production's (its first symbol's, an empty one's as
`#action-refusal` gives it) - the first symbol's is already in the slot the left-hand side takes, so
only an empty right-hand side writes one (`ARCHITECTURE_STACKS.md#stack-tops`). An action's refusal
reads this stack as it stands.

The read-time positions are the hook's alone, so the driver keeps them only with the position stack
and an `on_error` hook. Like the states, the positions the reduces after a read remove below the
read-time top are then kept (`saved_at`), and dropped when a new token is held, so the stack the
token was read on is whole at a refusal under every default-reduction mode: under `most` a
construct's opener reduced away by the defaults the token triggered still has its position. A
grammar without a hook, or under `positions = false`, keeps no read-time position and writes none
per reduce; its hook gets an empty `read_positions` (`test_positions_only_where_read`). The macro
does not read the hook's body, so `positions = false` on a hook that does read positions compiles:
such a hook gets `int2(-1, -1)` from `bison_position_at` at every depth
(`test_positions_only_where_read`). The hot loop gains a store per shift, and with read-time
positions a store per kept state.

`BisonRefusal.read_positions` (`bison_refusal_at`) lies beside `read_states`: entry `i` is the
position of the symbol the state `read_states[i]` was entered on. `bison_position_at(r, d)` reads
it by depth, 0 the top - the symbol just below the refused token - and answers `int2(-1, -1)` for
the start state's entry, a depth past the stack, a negative one, or a driver without positions;
`read_files` lies beside `read_positions`, and `bison_file_at(r, d)` gives the file of the position
`bison_position_at(r, d)` gives, `""` where that is `int2(-1, -1)`. A hook that places its error at
such a position names that file in `BisonAnswer.file`, and `p.err` prints it; an answer with a
position and no file prints the lexer's current file (`test_hook_answer_file`). A
kernel item `X ::= a b . c` of the state at depth 0 puts `b` at depth 0 and `a` at depth 1: a
symbol `j` places before the dot lies at depth `j - 1`. Under `accepting`, and on a cell under
every mode, the read-time stack still holds the constructs the refused token closed, so a hook
looking for an unclosed opener skips each one a closer above it closes. The copy is made on the
refusal only, once per hook call, into the record's own array.

The end of the token before the refused one is the lexer's to keep: the driver never holds two
tokens, and a copy per shift would be paid by every parse for the error path. A lexer that records,
before each scan, where the token it returned last ended (dasFlex's `prev_end`, `prev_end_line`)
gives a hook the position clang reports `expected ';' after expression` at, through `p.lexer`.
