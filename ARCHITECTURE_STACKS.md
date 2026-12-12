# dasBison architecture: the driver's stacks

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the stacks
the `[bison]` driver (`ARCHITECTURE_MACRO.md#macro-driver`) runs on - one integer top for all of
them, the slots values and tokens live in, the value stacks unit reductions share, the parse
context that holds them between parses, and the operation counters it carries.

## The stacks' top {#stack-tops}

Every stack of the driver is an array whose length only grows, written in place under an integer
top. The state stack, with positions the position stack, and every value stack and the token stack
share one top, `sp`: slot `k` of each is about the symbol in slot `k` of the state stack
(`#value-slots`). A shift writes slot `sp` of the state, token and position stacks and steps `sp`; a
reduce of `n` symbols writes the goto state, its value and, for an empty right-hand side, its
position in slot `sp - n` and sets `sp` to the slot above it. The read-time states (`saved`, with
the hook's read-time positions `saved_at`) run under their own count, `nsaved`, which a read sets to 0 and a reduce below
the read-time top steps once per state it keeps: a read sets `low` to `sp` and each kept state lowers it by one, so
`nsaved + low` is the `sp` of the last read, and since no reduce pops the start state's slot 0, a kept state's slot
`nsaved` is below that `sp`. A write is a store; a slot past the stack's length
grows the stack first through `bison_grow`, the one `[cold_path]` call - to its capacity when the
slot is within it, which allocates nothing, else to twice its length, so a deeper parse allocates
for each stack a logarithmic number of times and a parse no deeper than an earlier one over the
same context grows none. The stacks a shift writes - states, tokens, positions - the read-time stacks a
reduce keeps states in (`saved`, `saved_at`; `keep_stacks`), and every value stack
whose values are of a type the driver never finalizes (a basic value, a string, a raw pointer, a function
value - the `may_finalize` answer the in-place arguments of `#value-slots` use; `room_stacks`) share one
guard: the local `room`, the shortest of their lengths. The macro decides membership once per stack,
before inference, from the types written for the stack's class (`class_types`): each result an action of a
rule of the class declares and each argument an action declares for a value of such a rule. The stack
joins when there is at least one and all are one type as written; a value of another type than the
stack's fails the compile, at the type gate's check or at the reduce function's move into the slot, so an
agreeing declaration is the stack's type. A class with no declaration, with two that differ as written, or
whose type is a reference, a smart pointer, a struct, a tuple, a variant or a container stays out. An
alias declared before the grammar's function is its target type here, so a class written only as that
alias joins or stays out as its target does; an alias declared after the function is an unknown name and
stays out, and so does a class written both as an alias and as its target, two spellings that differ. A shift tests
`sp` against `room` and a reduce `depth` before it calls the reduce function, one compare of two locals;
`sp <= room` holds after every shift and reduce, so a reduce of one symbol or more never takes the guard,
and an empty one has its slot `depth == sp` grown before its value is written. A kept read-time state
takes no guard: its slot is below the `sp` of the last read, which a shift or a room gate before that read
covered, and a read before both is at `sp = 1`, below which nothing is kept (`test_keep_in_room`,
`test_driver_one_guard_per_shift`). Past the room both call
one cold function per driver (`room_grow_name`), which grows every room stack the slot is past - a
reduce's the token stack and the room's value stacks of other classes too, which that reduce does not
write, so a stack can grow at an earlier slot than its own write would ask and the grow count of a parse
differs from per-write guards - and answers the shortest length, each stack's term in it, after keeping
it in the context's field `bison`room`. A parse's start reads `room` from that field, one read: the field
is written only after every grow of the cold function and stacks only grow, so it never exceeds a room
stack's length - a panic between two grows leaves the stacks unequal and the field at its last value,
and a new or user-reserved context holds 0 (`test_room_after_cut_grow`). The room's terms are emitted once
per driver, not at every gate, so a grammar's compile does not grow with the gates. The cold function is
entered once per growth event (`test_driver_one_guard_per_shift`, `test_stacks_grow_deep`,
`test_room_reset_after_grow`). A reduce function's value write in slot `depth` of a stack in the room is a
drop and a move with no test (`test_value_stacks_in_room`). Such a stack grows with the shift's stacks to
the parse's depth, so its slots above those its class's reduces wrote hold defaults: its length counts
slots, not values held, as for every stack (`test_refusal_writes_no_value`). That is the room's trade: a
value stack in the room holds as many slots as the state stack, so a context's memory for such a stack
follows the deepest parse rather than the deepest write of its class, and a context reserved deeper than
its parses allocates nothing for it. The read-time stacks make the same trade: `saved` (`int` slots) and,
with a hook that reads positions, `saved_at` (`BisonPos` slots: line, column and file) grow to the parse's
depth, not to the most states a reduce chain keeps, so a deep parse whose reduces keep few states - nested
parentheses - allocates more on its first parse over an unreserved context, and a deep right recursion,
which keeps to its full depth anyway, allocates the same; a later parse no deeper allocates nothing. An action that releases its own context (the misuse of
`#value-slots`) clears only the in-use mark, and a parse it then starts on that context only grows the
stacks, so `room` stays at most their lengths.
A value stack outside the room keeps a guard by its own
`length()` unless the reduce has moved a value out of a slot of the same stack - slot `depth + j`, an
indexed read that slot's existence makes good - so that write is a drop and a move with no test
(`test_reduce_write_guard_only_unread`). The helpers the driver calls only when a parse fails - the default error,
its expected set, the error texts, an action's or the lexer's failure, the hook's refusal record -
are `[cold_path]` too (a parse that ends before a token builds no record,
`ARCHITECTURE_ERRORS.md#end-before`), so a
`hot_path` annotation on a `[bison]` function holds the lint to the per-token path, which writes and
reads slots and allocates nothing. The entries above a top are stale and never read: every reader
- the reduce's goto and values, the read-time stack (`states[0 .. low)`, `low` never above `sp`, and
`saved[0 .. nsaved)`), the refusal's stack now (`states[0 .. sp)`) - stays below its top. The
position of a reduced symbol is its right-hand side's first, already in the slot the reduce keeps,
so a reduce of one symbol or more writes no position at all
(`ARCHITECTURE_ERRORS.md#stack-positions`).

Every int the driver reads from a table or a stack into a local - the default reduce, the cell's
action, the rule's length, the goto state - is spelled `int(...)`. A local initialized from an
element, which is a reference, simulates as a copy through the element's address
(`CopyRefValueLocAny` over `ArrayAt...`); inference drops the same-type cast and leaves a value, which
simulates as a typed set over the fused value read (`SetLocAny_TT<int>` over `ArrayAtR2V...`).
`test_driver_reads_elements_as_values` holds the drive at no element-to-local copy of an int. The
reduce table's entry, a function value, keeps the copy form: a value read of it (an `ExprRef2Value`
around the element, which inference keeps) simulates as a typed set over an unfused value read with its
array and index as child nodes (`Set_TT<Func>` over `ArrayAtR2V_TT<Func>`), five nodes against the copy's two
(`CopyRefValueLocAny` over the fused `ArrayAtArgLoc`).

## Values and tokens in their symbol's slot {#value-slots}

The value of the symbol in slot `k` of the state stack lives in slot `k` of its class's value stack
(`#unit-reduce`), and a shifted token in slot `k` of the token stack - bison's value stack beside its
state stack, one per class instead of one union. A reduce of `n` symbols at `depth = sp - n` reads
the right-hand side symbol `j` an action takes and names from slot `depth + j`, moving it out into a
local, so the slot is left holding the type's default - every token among them: its parameter is a
writable struct reference, through which an operator, a property or a function the action's module
declares anywhere may receive a field by `var`, which the macro cannot see when it runs, so the token
is the action's own copy (`test_token_moved_out`, `test_token_moved_in_every_shape`,
`test_token_field_to_writing_operator`). The one kind passed as its slot is a value whose declared type
the driver never finalizes - a basic value, a string, a pointer, a function value, not declared as a
reference: the parameter is a copy, which the action may change without reaching the value stack
(`test_reduce_loads_named_values`, `test_value_in_place_is_a_copy`). No
slot is read again after its reduce: the result is written after the action returns, the token stack
is written only by a shift, and a nested parse runs on a fresh context while the busy mark of
`#macro-stacks` is set (`test_nested_parse_leaves_outer_slots`). An action never releases the context
of the parse it runs in: `<func>_release()` or `release_<func>_stacks` inside an action clears the
mark, and a parse the action starts then runs on the running context and writes the slots of the
running parse. An argument the action's body never names is
not passed - the action's function has no such parameter (`named_arguments`): a copyable value -
a token, a basic value, a string, a pointer - is not read, and a value of a type the driver finalizes
is moved out and deleted before the action runs (`bison_drop_slot`, `#value-drops`,
`test_reduce_loads_named_values`). It writes its value in slot `depth` of its rule's
stack after the action returns, the right-hand side's reads all done. A symbol no action takes - a
token without an argument, a value of an action that names no argument - is not read and stays in
its slot. A slot is written only by the shift or the reduce that puts a symbol in it, and that write
replaces what it held: a stale slot holds a moved-out default, a value passed to its action as a copy, a symbol no action took, or what
a failed parse left below its top. What the write replaces is finalized by the rule of
`#value-drops`. Two rules writing one stack never meet in a slot, since a
slot holds one symbol at a time; the classes of `#unit-reduce` stay the unit of sharing because a
stack's element type is known only after inference (`#macro-stacks`).

## Values a parse leaves {#value-drops}

A value of a type that cannot be copied and whose `delete` frees only memory the value owns - an
array, a table, an iterator, a struct, tuple or variant of such members, the class daslang's
`typeinfo is_safe_to_delete` answers true for - has one holder, its slot or the local a reduce moved
it into, so the driver finalizes it where that holder lets it go: a value slot's write deletes what
the slot held before it moves the new value in (`slot_write`, on the branch that does not grow the
stack, whose new slots hold defaults); a reduce deletes each value it moved out for its action once
the action returns, so a value the action read without moving it on is finalized and one it moved
on leaves an empty local, and moves a value the action takes without naming it out of its slot and
deletes it before the action runs, so the slot holds a default and the next write over it finalizes
nothing twice (`test_unnamed_value_finalized_once`, `test_unnamed_values_heap_flat`); a refused action's result, which is never stored
(`ARCHITECTURE_ERRORS.md#action-refusal`), is deleted before the reduce returns. Each of these drops
is one call of `bison_drop_value`, which walks the value by its type: the elements of a fixed array
or an array, a table's values and a tuple's or variant's members that need a delete are dropped the
same way, and an array's or a table's buffer is freed by the builtin free - no `finalize` is called
for a builtin container at any depth, so none the grammar's module defines runs. A struct is walked
field by field instead of deleted only when `typeinfo is_pod_delete` holds for it: that trait asks
daslang's own finalizer lookup - the one `delete` makes - and holds when it finds no `finalize` but
the generated one, for the struct and every struct inside it, and nothing inside is an iterator, a
block, a lambda or a pointer the delete would free. The walk drops each field the generated finalizer
deletes (one that needs a delete, is not constant, not `@do_not_delete`, not a captured reference;
iterators first) the same way (`typeinfo bison_walk::bison_field_drops`, a module `bison_parser`
requires publicly, so `bison_macro` gets it through `bison_parser`) and zeroes the struct as `delete`
leaves it, so a container field calls no `finalize` of the module and a `@do_not_delete` field keeps
what it holds. The trait is also false for a struct with no heap inside, with a constant field, with a
handled type that is not POD, and for a class - each deleted as on main. Any other struct is
deleted, so a `finalize` `delete` finds runs once per value, however it is spelled
(`test_struct_finalize_lookup`); that includes a struct without one of its own that holds a struct
with one or an iterator, whose generated finalizer, compiled in the grammar's module, still finalizes
a container field by the module's `finalize` of the field's type (`FOLLOWUP_LEDGER.md`, "a struct the
language's lookup does not answer"; `test_container_values_freed_by_builtin`). A value a failed
parse - a refused token, the end of input, an action's refusal, a panic - leaves on a stack is
finalized by the next write over its slot, so a context holds at most one parse's leftovers and the
heap stays flat across failed parses (`test_left_values_heap_flat`, `test_unit_reduce_heap_values`);
`release_<func>_stacks` clears only the mark, and the leftovers of a panicked parse go the same way.

Every other value is not finalized: a copyable one - an integer handle, a vector, a token, a string,
a raw pointer, a lambda - and a non-copyable one whose `delete` would reach memory the value does
not own - a container, struct, tuple or variant holding a raw pointer, a class pointer or a lambda.
Its delete would free the pointees, and an action that copies a list (`:=`) instead of moving it
shares every pointee with its result, so the driver cannot know it holds the only reference; such a
value is dropped as `clear` drops an element, and its pointees stay the actions' to free
(`test_pointer_values_not_finalized`, `test_pointer_values_compile`). The deletes are
`static_if (!typeinfo can_copy(...) && typeinfo is_safe_to_delete(...))` statements, decided per
value stack at compile time: for a value type outside the class none survives inference, so a
grammar whose values are copyable runs the driver it had, and the per-token counts and the hot-path
lint do not change. A smart pointer cannot be a value: moving one into a slot is unsafe in daslang.

## Unit reductions {#unit-reduce}

A unit pass-through is `a: b` with no action, or with an action that only returns its argument -
one statement, a `return` of its one argument, which is not a reference: `$(x : T) => x`,
`$(x : T) : T { return <- x }` - when three types are one type as written: the argument's, less the
const a block argument has unless `var`; the action's result, declared or left to it; and the value
of `b`, the result its rule's first action declares (`passes_argument_on`). The macro runs before
inference, so a value of `b` left to inference, an upcast on the argument or the result, a typedef,
a const result - any other spelling - keeps the action called exactly as any action, under the same
type gate (`test_pass_through_needs_no_conversion`, `test_pass_through_conversions_called`). The value
of `a` needs no comparison: the gate checks the pass-through's result against the type of `a`'s first
action as it checks any action's, with the same message (`test_pass_through_lhs_type_kept`). The value of `b` is passed on as the value of `a`; the expression ladder of a C grammar, cast to unary to postfix to primary, is made of them. Such a
production whose two rules both yield puts `a` and `b` in one class (`share_unit_stacks`, a
union-find over the productions), and a class has one value stack, named after its least rule and
typed by that rule's first action. Its reduce has no reduce function: `b` sits in slot `depth` of
the class's stack, which is the slot `a` takes (`#value-slots`), so the reduce only writes the goto
state, and as a reduce of one symbol it writes no position (`#stack-tops`); a pass-through action is
not called, and the counters count its reduce among the free ones (`test_pass_through_action_moves_nothing`).
A unit rule with any other action - an effect, a copy, a conversion to another type - keeps its
reduce function and runs it, as does one whose symbol is a token (the token moves from the token
stack) or whose rule yields nothing. The `reclassify` hook runs after a pass-through action's reduce
as after any action's. The
type checks compare each action's and each pass-through's type with the type of the rule's first
action, not with a stack's, and the driver's loop sits under a `static_if` on all of them
(`make_type_checks`), so a class whose rules disagree fails with the check's message at the rule's
line alone - its stack, typed by the least rule, is never written a value of another type in code
the compiler infers. The tables are untouched: every unit reduce still runs, in the same order and in
the same states, so the refusals, their stacks and expected sets and the `reclassify` hook see the
stacks a driver that moves the value sees.

## Unit chains {#unit-chain}

A reduce that ends with a token held reads the cell of the state its goto wrote, the next turn's action, and
while that is a free unit's reduce (`unit_act[top]`: per state the free unit its default or a cell takes,
`unit_chain`) runs it in place: the bound tested, `reduces` stepped, the goto by `unit_lhs[top]` written in slot
`depth`, the new top's cell read. A free unit moves no value, and after a reduce's keep its slot `depth` is not
below `low`, so it keeps no read-time state; a `reclassify` hook's changed kind counts as a read and sets `low` to
`sp`, so with a hook the chain starts only while `low <= depth`, else the unit is a turn whose keep saves the state
(`test_unit_chain_after_retag`). Stacks, refusals and every counter but `turns` are then a turn per unit's; no
table the error path reads changes (`test_unit_chain_in_reduce_step`). With the hook a unit with an action is a turn.

## The parse context {#macro-stacks}

The driver's stacks - the states, the shifted tokens, the read-time states, with positions the
position stack and its read-time copy, and one value stack per rule that yields, or per class of
rules a unit reduce joins (`#unit-reduce`) - are `array`s held between parses in a parse context:
the public struct `<func>`Stacks`, a field per stack (`add_stack_context`) and the in-use mark
`bison`busy`. A value stack's element type is `typedecl` of its class's least rule's first action
called on `default<P>`, so each field has the type the action returns, with no boxing; the macro
runs before inference, so it cannot tell two classes of one type apart and gives each its own field.
The macro emits `<func>_with(var p : P; var bison`s : <func>`Stacks)`, which calls the driver - the
private `<func>`bison`drive`, which takes the tables too (`ARCHITECTURE_MACRO.md#macro-driver`) - and
makes the annotated `<func>(p)` call it on a private global context (`add_context_parse`), so `@@func`
stays one function. `make_<func>_stacks(n)` makes a context with every stack reserved to `n` entries: the
length stays 0, and the first writes grow each stack to its capacity without allocating
(`#stack-tops`). With an `on_error` hook the context also holds the refusal record the hook is
handed (`bison`refusal`, `ARCHITECTURE_ERRORS.md#error-hook`), never reserved: each refusal
rewrites every field.

The driver works on the context where it is: it takes it by reference, reads and writes every stack
as a field of it (`ARCHITECTURE_MACRO.md#macro-driver`), and starts a parse by writing the start state in
slot 0 and setting `sp` to 1 and `nsaved` to 0 - a fixed number of stores, however many stacks the
grammar has. No stack is moved, copied or cleared per parse; what an earlier parse left in the slots
is stale under the new tops (`#stack-tops`, `#value-slots`). Reuse needs no declaration and changes
no grammar: a parse no deeper than one before over the same context grows no stack, and
`test_no_allocation_after_warmup` pins it - after one parse of a 2,001-token sum, each later parse
allocates 0 heap blocks; a deeper input grows the stacks once, then 0 again; a failed parse followed
by a good one gives the good one's value and 0 blocks.

`[bison(stack_reserve = N)]` initializes the global context with `make_<func>_stacks(N)`, so the
reservation happens when the program's context starts and the FIRST one-argument parse no deeper
than `N` allocates nothing in the driver either; without it the global starts empty. A caller that
holds its own context reserves it when it makes it, and pays the memory only where it holds one
(`test_parse_context`).

A parse marks its context in use at its start and releases the mark before every return (accept, a
refused token, a lexer error, an action's refusal; `make_release`). A parse started inside an action
of a running parse over the same context finds the mark set, leaves the context alone and runs on a
fresh context of its own, a local of its `<func>_with` call, which it grows on every call and frees
when the nested parse returns, accepted or refused, its result copied or moved out first: a stack of
a type the driver finalizes is freed with the values left in it by the walk of `#value-drops`, any other
stack loses its buffer only (`bison_free_stack`), and the refusal record is deleted
(`test_nested_parse_heap_flat`). The nested branch runs its parse under a `try`: a panic out of the
nested parse's action is recovered there, the fresh context freed the same way, and the panic raised
again with its text (`bison_panic_again`: the caught text is `this_context().last_exception`, which
`panic` ends with a line break) - so it reaches the outer action and the caller as a direct panic
would, and the fresh context leaves nothing (`test_nested_panic_frees_context`). Only the nested
branch pays for the `try`; the parse that is not nested has none. The outer parse's stacks are untouched, and they are the ones the context keeps
(`test_reentrant_parse`). A nested parse over a context of its own allocates nothing after its
warm-up. A parse that panics out of an action leaves the mark set, the outer parse of a nested panic
among them: daslang runs neither a `finally` nor a scope's end on a panic, and a parse that is not
nested runs no `try`, which would cost every parse a recovery point. Every later parse over that
context is then right but runs on a fresh one, which it frees; a
caller that recovers from the panic calls `release_<func>_stacks(ctx)` - `<func>_release()` for the
global context - and the next parse reuses the stacks (`test_panic_in_action`). The global context is the program context's, so two contexts never share it. Actions are
not handed it; the `on_error` hook is handed its refusal record, the context's own, which the next
refusal over the context rewrites, so a hook copies what it keeps past its return
(`ARCHITECTURE_ERRORS.md#error-hook`).

## Operation counters {#op-counters}

`[bison(counters = true)]` gives the context `<func>`Stacks` a field `counts : BisonCounts`, one
`int64` per `BisonCount`, and makes the driver add one to a counter at each operation it counts:
loop turns, `defred`, `no_read` (as `defaulted_reads`), ACTION and GOTO reads, lexer calls, shifts, reductions (free
unit ones and action calls apart), tests of the production number on a reduce's way to its work,
state writes, token writes and the token reads of actions, the values moved out for an action and
value writes (a value moved out only to be finalized is no value read), read-time
states kept, slot writes that grow a stack, refusals and accepts, entries into the shared guard's cold path. The counts are exact and do not depend on the machine, so a test pins them
(`test_operation_counts`) and a change that adds work per token turns it red. Without the argument
every counting statement is absent - `tick` returns no statement - and the driver is the one the
grammar has without the option. Counters are for counting, not for timing: a counted driver runs
an extra statement per operation.

`[bison(counted = "name")]` emits a second public parse function, `name`, over the same rules with
counters on - `name(p)`, `name_with(p, ctx)`, `make_name_stacks`, `name_counts()` - so a program
pins the counts of the grammar it ships without a second copy of its rules, and the annotated
function stays the uncounted one (`test_counted_twin`). The twin has a driver, reduce functions and a
context of its own and reads the annotated function's table globals and calls its action functions
(the `tables` prefix of the spec); it carries no type checks, which the annotated function's driver
makes over the same actions, so it adds little to the module's compile beside its reduce functions.

`<func>_counts()` reads the global context's counts. A parse started inside an action of a running
parse over that context runs on a fresh context of its own (`#macro-stacks`),
whose counts are dropped with it, so the global counts hold the outer parses alone
(`test_counts_exclude_nested`). `ends_before` counts the parses that accept after `end_before`'s
end of input stood in for a token; a parse that refuses after the substitution counts a refusal
only (`ARCHITECTURE_ERRORS.md#end-before`).
