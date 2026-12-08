# dasBison architecture: the `[bison]` macro

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the
`[bison]` annotation over the core - its grammar, values, compile-time tables and generated driver
- and the `%bison~` reader, its text front end. How the driver fails - a refused token, an action's
refusal, the `on_error` hook - is `ARCHITECTURE_ERRORS.md`.

## The `[bison]` macro {#macro}

`[bison(tokens = Enum, lexer = scan)]` on `def name(var p : Parser) : T` - or a parser struct of
another lexer (`#lexer-contract`) - reads the body as a
grammar when the module compiles. The body holds calls only: `rule("lhs", "rhs")`, with or without
an action block, `prec_left` / `prec_right` / `prec_nonassoc("tok", ...)`, and one `root("rule")`, its
argument a literal (the first rule's left-hand side when absent, as in yacc). A right-hand side is text: an identifier
that is some rule's left-hand side is that rule, one that is a member of `Enum` is that token with
the member's value as its kind, a quoted character (`'+'`, `'\''`) is the token whose kind is its
byte, an empty string is the epsilon production, and a trailing `%prec NAME` gives the production
the level of `NAME`. A precedence argument is a token name, a quoted character or a bare
punctuation character, which names the token a right-hand side writes quoted (`\` is `'\\'`);
a name neither a token nor a quoted character is a pseudo-terminal no kind reaches (yacc's
`%prec UMINUS`). `scan` is the function the parser pulls tokens from: one token per call,
`p.lexer.tok.kind` its kind, `false` at the end of input or on a lexer error. `Enum` is the enum the module sees by that name: its own, else the one a module it requires -
directly or through a public require - declares; two such modules are an ambiguity, and an enum
only some other loaded module declares is unknown. The enum is read from the AST at parse time, so a member's value is an integer literal of any
width or sign (a typed enum's `200u8` included), `-` before one, or the previous member's plus
one; an expression (`1 << 3`, a constant's name) is refused.

`grammar_from_text` turns the text into the core's builder; the macro adds nothing to the
construction. A terminal is keyed by its kind: two names for one kind are an error, so an enum
member cannot alias a quoted byte. The kind map the driver reads is an array indexed by kind,
which bounds kinds to `0 .. 65535`.

## The lexer contract {#lexer-contract}

The generated driver reads the lexer by field name, not by type: the macro emits the driver per
function, and inference types each read against the parser struct that function takes - `Parser`
for a dasFlex lexer, or any struct with `ParserStatus`'s fields (`failed`, `err`, `line`, `col`)
and a `lexer`, the status fields typed as `ParserStatus` types them (`failed : bool`, `err :
string`, `line`, `col : int`, `pending : bool`). `scan(var lexer) : bool` returns `true` with the token in
`lexer.tok`, or `false` at the end of input or, with `lexer.failed : bool` set, on an error the
lexer words in `lexer.err : string` at `lexer.line` / `lexer.col : int`; `lexer.file : string`
names the input, `""` none. Of a token the driver reads `kind : int`, `line` and `col : int`, and
it keeps the token whole on `array<typedecl(p.lexer.tok)>`, so a token with more fields (a
pp-token's `has_space`, `at_bol`, `sym`) or other ones (a hand-written lexer's value) reaches an
action as it was scanned, typed as the action's argument. A token is a plain value: the driver
copies every token it shifts onto that stack, so a token carrying an array would allocate per
shift. The macro reads the parser struct, its `lexer` and its token from the AST before inference
and fails the compile at the function when a field of the token does not copy or `kind` is not an
`int`, naming the field; a type declared after the function is not resolved there and goes to
inference unchecked, which reports the builtin error at the driver.
The `%bison~` reader writes `var p : Parser` (`#reader`), so another lexer drives a grammar
through `[bison]` only. The two helpers that read the
parser, `bison_lexer_failed` and `bison_syntax_error`, are generic in it. There is no interface
class: one would put a virtual call per token on the driver's path and a conversion of every token
into the interface's type. For `Parser` the driver compiles to the interpreter nodes the
`FlexLexer`-typed driver did - the same node per statement, the two error helpers called as their
generic instances, whose bodies are the old ones node for node. `parser_open` and `text(lx, t)`
are the dasFlex lexer's; another lexer opens itself and reads its own text.

## Values {#values}

Every symbol on the parse stack has a value or none. A named token's value is its token, as the lexer scanned it; a
quoted character has none. A rule yields a value when an action of it returns one (a declared
result type other than `void`, or a `return` with a value in the block, not counting the blocks
nested in it); its type is the result type of the first such action. Every action of a rule
yields or every action of it does not. An action takes the values of its right-hand side in
order, or no argument at all; a production without an action passes its one value on (yacc's
`$$ = $1`) and is an error when it carries none or several in a rule that yields. A rule that
yields no value runs its actions for their effect. The root yields, and its value is the parser's
result.

Each action becomes a private function `<name>`bison`act`<i>(var p : Parser; args...)`, its result
type the block's or inferred. Its arguments are `var`: the value is popped off its stack and
belongs to the action, which can grow a list it was handed and return it. The parameter and the
arguments are generated variables - the grammar fixes their number and the macro their `var` - so
the argument lints skip them, while the body is linted as the user wrote it. The block's body runs
in that function, so `p` - the parser function's parameter, under its own name - is in scope and
nothing else of the parser is.

The value stack is one `array<T>` per rule that yields, plus `array<typedecl(p.lexer.tok)>` for the tokens
and `array<int>` for the states. `apply` runs before type inference, when no action's result type
is known, so the macro cannot write a `variant` of the value types; it declares each rule's stack
as `array<typedecl(<first action>(p, default<args>...)) -const>`, which inference resolves. A stack
per symbol is exact: a reduce pops from the top of the parse stack, so the topmost value of a rule
is the last element of that rule's array. The stacks are plain arrays in the interpreter and the
JIT alike, with no tag to test and no boxing. The type agreement the typed stacks cannot report
by themselves - another action of the rule, or a pass-through, against the stack's type - is a
`static_assert` the driver opens with, reported at the rule's line.

## Compile-time tables {#compile-time-tables}

The annotation's `apply` builds the tables through `build_lalr` and `resolve_precedence` and stores
the resolved copy as private globals of the user's module - `action`, `goto`, the kind map, the
terminal names, the left-hand side and length of every production (`prod_columns`, the columns
`lr_parse` hands `lr_expected` too), `defred` and `defaulted` - each a `to_array_move` of a fixed
array literal, the pattern dasFlex's tables use - and `no_default`, the array of its cells made a
set by `bison_cell_set`, since a literal of a set has no element type to write.
`[bison(default_reduction = "most" | "consistent" | "accepting")]` is bison's `%define
lr.default-reduction` (`ARCHITECTURE.md#default-reductions`), `most` when absent; another value
fails the compile. The running program builds nothing; the macro module requires the core, the
user's module only `bison/bison_parser` through it.

`[bison(expected = N)]` is yacc's `%expect N` with bison's counts: exactly `N` shift/reduce conflicts
and no reduce/reduce one, else a compile error at the function, `conflict_mismatch`'s `expected N
shift/reduce conflicts, found M` and `expected 0 reduce/reduce conflicts, found K`, then the cells
in `format_report`'s `bison -v` words. `[bison(expected_rr = N)]` is bison's `%expect-rr N`: exactly
`N` reduce/reduce conflicts, each resolved by the rule order (the production written first wins),
else the same error with `expected N reduce/reduce conflicts, found K`; beside `expected` each count
is checked against its own number, and alone it leaves shift/reduce conflicts to the warning below.
An `expected` or `expected_rr` that is not an int of 0 or more fails the
compile; `expect` is a reserved word, and annotation argument names accept only a few keywords.
Without `expected`, a default-resolved conflict is `conflict_warning`'s compile warning, given the
way the style lint gives findings. The lint's path is its caller's: its `[lint_macro]`, run in a
module that requires `daslib/style_lint`, reports into the compile (`macro_style_warning`); a
runner's `*_collect` call gets an array; a bare call logs. No caller hands an annotation an array,
so the warning is `macro_style_warning` at the function when the module sees `style_lint`, and
`to_log(LOG_WARNING, ...)` otherwise - a lint runner's compile included, so it does not fail the file.
`style_lint_armed` is the twin of `daslib/style_lint`'s private `st048_requires_match` - the
program's modules scanned for one the compiling module sees directly - and a public daslib "module
X is visible from here" helper would fold the two.

## The generated driver {#macro-driver}

The function's body becomes one loop over one state stack (`#stack-tops`). Each turn reads the top
state and its `defred` once. With no lookahead held, in a `defaulted` state below the reduce bound,
it takes the reduce by `defred` without calling the lexer - `lr_no_read_action`'s rule. Otherwise,
with no lookahead held, it calls the lexer: a token's kind goes through the kind map to its
terminal, the lexer's `false` becomes the `<end>` terminal, or a lexer error. It then takes the
cell's action, or for a zero cell the state's default reduce unless the cell is in `no_default` -
`lr_action`'s rule. Both rules are written into the loop rather than called: the loop runs them on
every token and every reduce, and a call per turn into another module is what an inner loop pays
most for under split JIT code generation; `lr_action` and `lr_no_read_action` stay the one
statement of the rules for `lr_parse` and the refusal's substitution test. A shift writes the
state and pushes the token and drops the lookahead; accept pops the root's value and returns it; a
reduce saves the read-time states its cut removes, then dispatches on the production to its arm,
one per production, which pops the right-hand side's values (into locals, last symbol first, so
the arguments never depend on evaluation order), calls the action function, pushes its result on
the rule's stack and writes the goto state. The arms, as many as the grammar's
productions, sit in a binary search on the production (`arm_tree`): an `if (prod < m)` splits a
range of more than four arms at its middle, and a range of at most four is a chain of
`if (prod == k) { ... continue }`. A reduce takes about log2 of the production count tests in
the interpreter, which runs an if chain test by test, where a flat chain would take half the
count on average; every arm stays an ordinary block the interpreter and LLVM both take as
written, and the arms, their order of effects and the tables are those of the flat chain. `LR_MAX_REDUCES` bounds the reduces between two shifts, as in `lr_parse`;
at the bound the driver reads a token if it holds none, so the refusal names one and its expected
set, as `lr_parse` does.

When an action runs, relative to the lexer:
- Whether the next token is scanned when an action runs depends on the path, not the state: the
  action runs before the scan exactly when the driver holds no token, i.e. every state since the
  last shift was `defaulted`. This is bison's `yydefault`, taken before `yylex`. `S: t X; X: n |
  n l r` on `t n`: `S ::= t X .` is defaulted, yet the end token is already held when its action
  runs, because `X ::= n` reduced in a state that shifts `l`.
- Otherwise the next token is already scanned: it is in `p.lexer.tok`, and the lexer's state is
  past it.
- An action may rely on its own values and on the effects of every action of the reduces before
  it. An action whose effect the lexer must see for the next token (a declared name the lexer
  consults) needs every state between it and the previous shift defaulted; the tables'
  `defaulted` says which are.
- Under `most` a token with no action in an inconsistent state is reduced on until a state with
  no default refuses it, as in bison: the actions of those reduces have run when the parse fails.
  Under `most` and `consistent` the reduces of defaulted states pending since the last shift run,
  with their actions, before the lexer is called again, so also before a lexer error is reported.
  The refused token, its position and the expected set are those of `accepting`
  (`ARCHITECTURE.md#default-reductions`).
- Under `accepting` every action runs after the next token is scanned.
Every node of the driver is marked generated and the action functions are not, so the style
lints over the user's module read each action as the user's code - its complexity, its length -
and skip the skeleton.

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

## The driver's stacks {#macro-stacks}

The driver's stacks - the states, the shifted tokens, the read-time states, with positions the
position stack and its read-time copy, and one value stack per rule that yields - are `array`s
kept between parses in a parse context: the public struct `<func>`Stacks`, a field per stack
(`add_stack_context`). A value stack's element type is `typedecl` of its rule's first action called
on `default<P>`, so each field has the type the local had, with no boxing. The macro emits
`<func>_with(var p : P; var stacks : <func>`Stacks)`, the driver, and makes the annotated
`<func>(p)` call it on a private global context (`add_context_parse`), so `@@func` stays one
function. `make_<func>_stacks(reserve)` makes a context with every stack reserved to `reserve`.
With an `on_error` hook the context also holds the refusal record the hook is handed
(`bison`refusal`, `ARCHITECTURE_ERRORS.md#error-hook`), moved in and back as the stacks are, and
neither cleared nor reserved: each refusal rewrites every field.

A parse moves each field into a local (`make_stacks`) and clears it - its length 0, its capacity
kept - so nothing a failed parse left on a stack is seen by the next; before every return (accept,
a refused token, a lexer error, an action's refusal) it moves each local back into its field
(`make_stash`); after a good parse they hold its leftovers - the start state, the read-time states,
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
since the running parse holds them as locals, and grows stacks of its own on every call; the
outer parse's stacks are untouched. Each parse moves its stacks back when it returns, the inner
one first, so the outer's - the larger, as a rule - are the ones kept (`test_reentrant_parse`). A
nested parse over a context of its own allocates nothing after its warm-up. An array a move
overwrites is dropped as a local was before, and so is what a cleared stack held past its new
length: values owning heap data - strings, arrays - left on a stack by a failed parse are not
finalized, exactly as when the stacks were the function's locals. A parse that panics out of an
action leaves its context empty, and the next parse grows it again. The global context is the
program context's, so two contexts never share it; the hooks and actions are not handed it, and
`BisonRefusal` carries copies.

## The reclassify hook {#reclassify-hook}

`[bison(reclassify = fn)]` names `def fn(p : P) : int`, `P` the parser type: the hook re-decides
the kind of the token the driver holds after an action changed what that token means - a scope
closed by the reduce of an `if` whose `else` check read the next token, a scope opened by an empty
rule's action after the token past `{` was read. The held token is `p.lexer.tok`, where the lexer
left it: its kind, text and position. The hook reads them and whatever scope state the parser and
its lexer keep, without scanning; it takes the parser, not the lexer, because the scopes may live
in either. It changes nothing: its one effect is the kind it returns, and the call allocates
nothing. The driver's own state - the state stack, the value stacks, the held terminal - is locals
of the emitted function during a parse (`#macro-stacks`), not fields of `P`, so a hook cannot reach it. The macro calls `fn(p)` with
the function's `var` parameter, so a `var` parameter compiles too; a hook that writes through it -
the tests' hooks log their calls - must leave the lexer's position and `p.lexer.tok` alone.

The call's moment is in the reduce arm (`make_retag`): after the action function returns and the
goto state is pushed, before the arm's `continue`, in the arm of every production that has an
action, when a token other than the end of input is held. With no token held there is nothing to
re-decide - the action ran before the scan, so the lexer reads the next token with the action's
effect in place - and a shift or a production with no action changes nothing a kind depends on;
at the end of input there is no token. The hook's kind becomes `p.lexer.tok.kind` and, through the
kind map, the held terminal, so the next turn of the loop takes the action of the state it is in
on the new kind. Only the kind changes: the token's other fields stay as the lexer made them, and
the lexer's position is not moved. A changed kind counts as a read for errors: the refused token,
when it is refused, is reported with its last kind, and the expected set is the one of the stack
on which the kind changed.

What the hook cannot undo is the choice already made: the reduce that ran the action was chosen on
the token's OLD kind, and so was every reduce before it since the token was read. The tree is the
one a lexer that knew the new kind from the start gives only when the old and the new kind take the
same action in every state from the token's read to the hook's call. Under `most` a defaulted
state reduces without looking at the token, so those reduces are the same for every kind; a state
with more than one action, and every state under `accepting`, which reduces by default only on a
kind it accepts, chooses on the held kind. `test_reclassify_error` shows
the difference: a word the hook turns into ELSE after an `if`'s reduce is refused at its own
position under `most`, the ELSE coming where the `if` is reduced already, while under `accepting`
the word is re-decided while the `if` still takes an ELSE, so it is shifted as one and the next
token is refused - the tree a lexer that read ELSE there would give. The C11 example relies on
`most`: its scopes close in default reductions before the next token is read; under `accepting`,
which reads that token first, the typedef-scope cases f6, f9 and f16 are refused.

Without the argument `make_retag` emits nothing: the arms are the ones above, with no call and no
branch. With it, each arm of an action production gains two comparisons of the held terminal
(`term >= 0`, `term != eof`) and, when a token is held, the call and one comparison of the returned
kind with the token's; a changed kind costs the kind map's lookup and the error-state reset.

## Two front ends, one back end {#reader}

`[bison]` reads a grammar from `rule`, `prec_*` and `root` calls; `%bison~ name : Type, tokens = Enum,
lexer = scan ... %%` reads it from yacc-like text. The reader builds neither tables nor AST: its
`suffix` returns daslang source the parser reads in place of the text - `[bison(tokens = Enum,
lexer = scan, expected = N)] def name(var p : Parser) : Type` whose body holds a `prec_left` /
`prec_right` / `prec_nonassoc` call per precedence line, `root` for `%start`, and a
`rule("lhs", "rhs")` per alternative with its action as the block. The grammar therefore goes
through the one back end - `grammar_from_text`, `build_lalr`, `resolve_precedence`, the emitted
driver - and both forms of a grammar give the same tables, values and errors.

The declarations are `%left` / `%right` / `%nonassoc` (names as written, quoted characters
included), `%expect N` (the annotation's `expected`), `%expect-rr N` (its `expected_rr`), `%define lr.default-reduction VALUE` (the
annotation's `default_reduction`; no other `%define` variable is read), `%start NAME` (the root; without it the first
rule, as in yacc) and `%type <Type> names`; `//` and `/* */` on a declaration line comment it.
Each declaration's call - a precedence call, `root` - goes on the declaration's own line. The line
`%rules` separates them from the rules rather than yacc's inner `%%`: the text ends at the first `%%`, as every reader's does, so the formatter
and the other tools that skip reader text skip all of it. A rule is `name : alternative | ... ;`;
an alternative is names, quoted characters, an optional `%prec NAME` and an optional action in
braces, last; `%empty` or nothing is the epsilon alternative; `//` and `/* */` comment the rules.

An action is daslang code with `$$` and `$n` rewritten; its strings, characters and comments -
`/* */` nested, as daslang reads them - are copied as written, so a brace or a `$` in them is not
read. `$n` is the n-th symbol of the
alternative's right-hand side, valueless terminals counted. An action that reads no `$n` takes no
argument; one that reads any takes every value of the right-hand side, as `[bison]` requires, as
`_n : T` for each symbol `n` that carries a value - a named token as its `FlexToken`, a rule that
yields as its type - and `$n` becomes `_n`. A rule yields when the text types it or one of its
actions writes `$$` or returns a value - a `return` whose next token on its line, past blanks and
block comments, is not `;`, `}` or `)`; an opening parenthesis is a value, even when its line ends
there. The types come from the text: the root's is the header's,
another rule's its `%type`; an action of a typed rule declares that result type, and an untyped
rule's type is inferred by `[bison]` from its first action (`#values`). `$$ = value` becomes
`return value`, so it ends the action; a value that has to move is returned with `return <- $n`.
`$n` on a quoted character or a rule that yields nothing, past the right-hand side, or on a rule
whose type the text does not declare is the reader's error.

The source keeps one output line per input line. An alternative's call goes on the line its action
starts on (its last symbol's when it has none), a multi-line action keeps its lines, calls that
share a line are separated by `;`, and the closing `}` takes the `%%` line. The parser is told the
source starts at the reader's line in the user's file, so `[bison]`'s errors at a rule, daslang's
errors inside an action and the reader's own errors - placed at the reader's line plus the line in
the text - all land on the line the user wrote.
