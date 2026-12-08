# dasBison architecture: the driver's stacks

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the stacks
the `[bison]` driver (`ARCHITECTURE_MACRO.md#macro-driver`) runs on - the state stack's integer top,
the value stacks unit reductions share, and the parse context that keeps them between parses.

## The state stack's top {#stack-tops}

The state stack and, with positions, the position stack are arrays whose length only grows; an
integer `sp` is their top, shared by both. A shift writes slot `sp` - a push only when `sp` is the
length - and steps `sp`; a reduce of `n` symbols writes the goto state in slot `sp - n` and sets
`sp` to the slot above it, so a reduce of one symbol or more is two stores and one more for an
empty right-hand side's slot, never a resize. The entries above `sp` are stale `int`s and `int2`s,
which own nothing and are never read: every reader - the reduce's goto, the read-time stack
(`states[0 .. low)`, `low` never above `sp`), the refusal's stack now (`states[0 .. sp)`) - stays
below `sp`. The position of a reduced symbol is its right-hand side's first, already in the slot
the reduce keeps, so a reduce of one symbol or more writes no position at all
(`ARCHITECTURE_ERRORS.md#stack-positions`). The value stacks and the token stack keep `push` and
`pop`: their elements may own heap data, and a popped slot is dropped then, so no stale value is
left to free twice or to leak.

## Unit reductions {#unit-reduce}

A unit pass-through is `a: b` with no action, the value of `b` passed on as the value of `a` - the
expression ladder of a C grammar, cast to unary to postfix to primary, is made of them. Such a
production whose two rules both yield puts `a` and `b` in one class (`share_unit_stacks`, a
union-find over the productions), and a class has one value stack, named after its least rule and
typed by that rule's first action. Its reduce is an arm with no pop and no push: the value of `b`
is already the top of the stack `a` reads, so the arm only writes the goto state, and as a reduce of
one symbol it writes no position (`#stack-tops`). One stack for several rules is sound because the
driver pops values strictly in the order the state stack pops symbols, whichever rule they belong
to. A unit rule with an action - a copy, a conversion to another type - keeps the ordinary arm and
runs it, as does one whose symbol is a token (the token moves from the token stack) or whose rule
yields nothing. The type checks compare each action's and each pass-through's type with the type of
the rule's first action, not with a stack's, and the driver's loop sits under a `static_if` on all
of them (`make_type_checks`), so a class whose rules disagree fails with the check's message at the
rule's line alone - its stack, typed by the least rule, is never pushed a value of another type in
code the compiler infers. The tables are untouched: every unit reduce still runs, in the same order
and in the same states, so the refusals, their stacks and expected sets and the `reclassify` hook
see the stacks a driver that moves the value sees.

## The driver's stacks {#macro-stacks}

The driver's stacks - the states, the shifted tokens, the read-time states, with positions the
position stack and its read-time copy, and one value stack per rule that yields, or per class of
rules a unit reduce joins (`#unit-reduce`) - are `array`s
kept between parses in a parse context: the public struct `<func>`Stacks`, a field per stack
(`add_stack_context`). A value stack's element type is `typedecl` of its class's least rule's first
action called on `default<P>`, so each field has the type the local had, with no boxing. The macro emits
`<func>_with(var p : P; var stacks : <func>`Stacks)`, the driver, and makes the annotated
`<func>(p)` call it on a private global context (`add_context_parse`), so `@@func` stays one
function. `make_<func>_stacks(reserve)` makes a context with every stack reserved to `reserve`.
With an `on_error` hook the context also holds the refusal record the hook is handed
(`bison`refusal`, `ARCHITECTURE_ERRORS.md#error-hook`), moved in and back as the stacks are, and
neither cleared nor reserved: each refusal rewrites every field.

A parse moves the whole context into a local, `bison`s`, names the stacks it uses as local
references into it (`make_stacks`), and clears every stack - its length 0, its capacity kept - so
nothing a failed parse left on a stack is seen by the next; before every return (accept, a refused
token, a lexer error, an action's refusal) it moves the local back into the context (`make_stash`); after a good parse they hold its leftovers - the start state, the read-time states,
tokens a reduce did not pop - which the next parse's clear drops. Reuse needs no declaration and
changes no grammar: a parse no deeper than one before over the same context grows no stack, and
`test_no_allocation_after_warmup` pins it - after one parse of a 2,001-token sum, each later parse
allocates 0 heap blocks; a deeper input grows the stacks once, then 0 again; a failed parse
followed by a good one gives the good one's value and 0 blocks.

`[bison(stack_reserve = N)]` initializes the global context with `make_<func>_stacks(N)`, so the
reservation happens when the program's context starts and the FIRST one-argument parse no deeper
than `N` allocates nothing in the driver either; without it the global starts empty. A caller
that holds its own context reserves it when it makes it, and pays the memory only where it
holds one (`test_parse_context`).

A parse started inside an action of a running parse over the same context finds the fields empty,
since the running parse holds them in its local, and grows stacks of its own on every call; the
outer parse's stacks are untouched. Each parse moves its stacks back when it returns, the inner
one first, so the outer's - the larger, as a rule - are the ones kept (`test_reentrant_parse`). A
nested parse over a context of its own allocates nothing after its warm-up. An array a move
overwrites is dropped, as a local is at the end of its scope, and so is what a cleared stack held
past its new length: values owning heap data - strings, arrays - left on a stack by a failed parse
are not finalized. A parse that panics out of an action leaves its context empty, and the next
parse grows it again. The global context is the program context's, so two contexts never share
it. Actions are not handed it; the `on_error` hook is handed its refusal record, the context's own,
which the next refusal over the context rewrites, so a hook copies what it keeps past its return
(`ARCHITECTURE_ERRORS.md#error-hook`).
