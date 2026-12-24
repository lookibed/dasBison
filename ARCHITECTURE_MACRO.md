# dasBison architecture: the `[bison]` macro

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the
`[bison]` annotation over the core - its grammar, values, compile-time tables and generated driver.
How the driver fails - a refused token, an action's refusal, the `on_error` hook - is
`ARCHITECTURE_ERRORS.md`; the driver's stacks - their tops, the value stacks unit reduces share, the
parse context that keeps them - are `ARCHITECTURE_STACKS.md`; the `%bison~` reader, the text front
end, is `ARCHITECTURE_READER.md`.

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
names the input, `""` none - the file of the last token read, which the driver copies into the
position of each token it shifts (`ARCHITECTURE_ERRORS.md#stack-positions`), so a lexer whose input
spans files refreshes `file` when a token's file changes. Of a token the driver reads `kind : int`, `line` and `col : int`, and
it keeps the token whole on `array<typedecl(p.lexer.tok)>`, so a token with more fields (a
pp-token's `has_space`, `at_bol`, `sym`) or other ones (a hand-written lexer's value) reaches an
action as it was scanned, typed as the action's argument. A token is a plain value: the driver
copies every token it shifts onto that stack, so a token carrying an array would allocate per
shift. The macro reads the parser struct, its `lexer` and its token from the AST before inference
and fails the compile at the function when a field of the token does not copy or `kind` is not an
`int`, naming the field; a type declared after the function is not resolved there and goes to
inference unchecked, which reports the builtin error at the driver.
The `%bison~` reader writes `var p : Parser` (`ARCHITECTURE_READER.md#reader`), so another lexer
drives a grammar through `[bison]` only. The two helpers that read the parser, `bison_lexer_failed`, `bison_error_at` and `bison_default_text_at_read`, are generic in it. There is no interface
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
type the block's or inferred, its parameters the arguments the block's body names. Its arguments are
`var`: a moved-out value belongs to the action, which can grow a list it was handed and return it;
a value passed in its slot reaches it as a copy (`ARCHITECTURE_STACKS.md#value-slots`). An argument the body never names is no parameter: the reduce does not read a
copyable value for it and moves a value the driver finalizes out and deletes it
(`ARCHITECTURE_STACKS.md#value-slots`); its declared type is one more check of the type gate
(`#values`), so a type that is not the value's fails at the rule as for a named one, and a declared
reference fails in the macro. The parameter and the
arguments are generated variables - the grammar fixes their number and the macro their `var` - so
the argument lints skip them, while the body is linted as the user wrote it. The block's body runs
in that function, so `p` - the parser function's parameter, under its own name - is in scope and
nothing else of the parser is.

The value stacks are one `array<T>` per class of rules that yield, plus
`array<typedecl(p.lexer.tok)>` for the tokens and `array<int>` for the states. A class is the rules
action-less unit productions join (`ARCHITECTURE_STACKS.md#unit-reduce`); a rule no such production
names is a class of its own. `apply` runs before type inference, when no action's result type is
known, so the macro cannot write a `variant` of the value types; it declares a class's stack as
`array<typedecl(<first action of the class's least rule>(p, default<args>...)) -const>`, which
inference resolves. A value lives in the slot of its symbol's state-stack entry
(`ARCHITECTURE_STACKS.md#value-slots`), so a class's array holds the values of every rule of the
class at their symbols' slots: in `e: e '-' t` with `e: t` action-less, `e`'s value sits in the
slot of `e` and `t`'s in the slot of `t`, both in one array. The stacks are plain arrays in the
interpreter and the JIT alike, with no tag to test and no boxing. The type agreement the stacks
cannot report by themselves - another action of the rule, or a pass-through, against the type of
the rule's first action, compared as action types, not as stack types - is a `static_assert` the
driver opens with, reported at the rule's line; the driver's loop and every reduce function are
compiled only when every check holds, so a mismatch is reported by its check alone. Every gate,
the `counted` twin's too, is `static_if` on one constant, `<f>`bison`types_agree`, the checks'
conjunction (equal checks once): the code grows with the checks once, not per reduce function.

## Compile-time tables {#compile-time-tables}

The annotation's `apply` builds the tables through its `builder` (`ARCHITECTURE.md#builder-option`) and `resolve_precedence` and stores
the resolved copy as private globals of the user's module - `action`, `goto`, the kind map, the
terminal names, the left-hand side and length of every production (`prod_columns`, the columns
`lr_parse` hands `lr_expected` too), `defred` and `no_read`, and `no_default`, the array of its
cells made a set by `bison_cell_set`, since a literal of a set has no element type to write. An int
table is `bison_int_table(n, fill, [chunks])`: decimal cells, a run of the most frequent cell
(`fill`) as `zN`, cut at cell ends into chunks of at most `BISON_TABLE_CHUNK` bytes (under MSVC's
16,380-byte string literal of an AOT build), decoded at module init: a node per chunk, not per
cell. The names are a `to_array_move` of a fixed array literal. `[bison(default_reduction = "most" | "consistent" | "accepting")]`
is bison's `%define lr.default-reduction` (`ARCHITECTURE.md#default-reductions`), `most` when absent; another value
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

The function's body becomes one loop over one state stack (`ARCHITECTURE_STACKS.md#stack-tops`). The top state and the
turn's action are locals; `defred` is read only on a path that takes the default reduce. With no lookahead held the loop reads `no_read[top]`,
`lr_no_read_action`'s answer per state, which the macro emits: a defaulted state's reduce, taken without calling the lexer, else 0, and then
it calls the lexer: a token's kind goes through the kind map to its
terminal, `bison_terminal`'s rule written at the site with the map's length a constant, the lexer's `false` becomes the `<end>` terminal, or a lexer error. It then takes the
cell's action, or for a zero cell the state's default reduce unless the cell is in `no_default` -
`lr_action`'s rule (`make_cell`), the lookup emitted only for a grammar with a `%nonassoc` error cell
(`test_no_nonassoc_lookup`); a kind the grammar does not know, terminal -2, has no cell and takes the
default reduce alone, and is a held token to those reduces as any other. A reduce that ends with a token held takes the next cell itself
(`ARCHITECTURE_STACKS.md#unit-chain`); the action is tested by its sign: a reduce below the bound, a shift or the accept, an error last.
The cell's rule is written into the loop rather than called: the loop runs it on
every token and every reduce, and a call per turn into another module is what an inner loop pays
most for under split JIT code generation; `lr_action` and `lr_no_read_action` state the rules for
`lr_parse` and the refusal's substitution test, and `test_driver_matches_lr_parse` holds the
loop's run to `lr_parse`'s over the same tables. A shift writes the
state and the token in slot `sp` and drops the lookahead; accept moves the root's value out of its
slot, `sp - 1`, and returns it; a
reduce saves the read-time states its cut removes, then reads the reduce table at the production:
one entry per table production, built at compile time, the address of the production's reduce
function or null. The reduce function, `<func>`bison`red`<i>`, takes the parser and the parse
context by reference and the reduce's `depth`; it moves the right-hand side's values its action
takes out of their slots (into locals, last symbol first, so the arguments never depend on
evaluation order), calls the action function, and writes its result in slot `depth` of the rule's
stack (`ARCHITECTURE_STACKS.md#value-slots`); with an action that calls `bison_refuse` in the grammar, it answers whether its
action refused, and a refusing action's answer comes before the write (`ARCHITECTURE_ERRORS.md#action-refusal`). A null entry is a reduce that moves no value and runs nothing - an action-less
unit rule whose class shares one stack (`ARCHITECTURE_STACKS.md#unit-reduce`) - so the call is
skipped. The goto after it is one uniform block for every production: the `lhs` and `len`
columns give the rule and the cut, the GOTO cell the state, written in its slot. A reduce
thus finds its work by one indexed read and makes no test of the production's number, where a
chain or a search of tests on it would cost a test per step in the interpreter, which runs an if
chain test by test; daslang has no `switch` for the compiler to turn into a jump. The reduce
functions are plain functions and the table holds function pointers, not lambdas: nothing is
captured, and a reduce allocates nothing. The table's global starts empty and is filled by a
`[cold_path]` function, never by its initializer: an action may start a parse of the same grammar,
and a global initialized from functions that read it is an initialization loop. An `[init]`
function of the module calls the fill, and a parse's start on a context calls it while the table
is empty - one length test per parse, none per reduce - since a global initializer or an `[init]`
of this module or of a module that requires it may parse before that `[init]` runs
(`test_parse_at_module_start`). Every other global the driver reads - the tables, the names, the
`kind_names` table, the global context - is initialized by its own initializer from constants and
the macro's own functions, placed where the `[bison]` function stands in the module: daslang
initializes a module's globals in declaration order, so a global of the grammar's module declared
above the `[bison]` function finds them empty and cannot parse, one declared below it can.
The driver and every reduce function read and write each stack as a field of the context argument
they work on in place, `bison`s.<stack>` (`stack_fields`, `ARCHITECTURE_STACKS.md#macro-stacks`), and
bind none to a local; a read at a local index is one fused interpreter node off the argument
(`test_stacks_read_off_context`). The tables it reads are const arguments of the function it runs in, `<f>`bison`drive`,
which `<f>_with` calls with the globals once per parse, after filling the reduce table; the drive
names no global and no local copy or reference of a table (`test_driver_loop_reads_no_global`). A
global of a module without `solid_context` is looked up by its mangled name at every interpreted
access; a table read with a local index is one interpreter node through an argument and two through
a local reference, which the interpreter does not fuse with a local index. `LR_MAX_REDUCES` bounds
the reduces between two shifts, as in `lr_parse`; at the bound the driver reads a token if it holds
none, so the refusal names one and its expected set, as `lr_parse` does.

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
The generated code lives in the user's module, so a name it uses bare is resolved among that
module's names too: a function of the module whose signature matches wins over a generic helper or
builtin - `bison_drop_slot`, `bison_grow`, `bison_free_stack`, every helper that takes the parser as
`auto`, `reserve`, `key_exists` - with no diagnostic, one with a concrete function's signature makes
the call ambiguous, and a struct of the package's name makes its constructor ambiguous. Every call the
generated code makes to a function of `bison_parser` - in the driver, the reduce functions,
`<func>_with`, `make_<func>_stacks` and the table initializers - is spelled `bison_parser::<name>`,
the `BisonPos` it builds `bison_parser::BisonPos`, the builtins `$::length` and `$::empty` (in nodes
the macro builds, since a template cannot spell `$::`) and `builtin::reserve`, `builtin::key_exists`,
`builtin::to_array_move`, so each reaches the package's or the builtin's function whatever the module
defines; a call inside a helper resolves in `bison_parser`, and the types the macro names
(`BisonRefusal`, `BisonCounts`) are resolved where the macro is compiled
(`test_helpers_resolve_to_bison`). A dropped rule value, and a context's stack of
such values (`bison_free_stack`), is walked by its type in `bison_drop_value`, which calls no
`finalize` for a builtin container at any depth (`ARCHITECTURE_STACKS.md#value-drops`); a helper
generic over the parser keeps no container local, handing the held token's kind to a function of
`bison_parser` (`bison_default_text_at_read_of`) that frees its own. Two spellings stay the
language's: the walk's `delete` of an iterator, a lambda or a struct with a `finalize` of its own,
which calls the `finalize` the type has in the grammar's module, and `invoke` of the reduce table's
entry. The walk asks `typeinfo is_pod_delete`, daslang's own finalizer lookup, whether a struct is
walked; its field drops are the `typeinfo` macro `bison_walk::bison_field_drops`, in a module
`bison_parser` requires, and call `bison_parser::bison_drop_value`.
Every node of the driver is marked generated and the action functions are not, so the style
lints over the user's module read each action as the user's code - its complexity, its length -
and skip the skeleton.

A production's reduce function is built as AST nodes - its stack references, its reads, the
action's result local, the slot write, the drops, the counters' ticks and the type gate around them -
except two pieces that stay `qmacro` templates: a refusing action's check (`if (p.failed) { ...;
return true }`) and the function's answer (`reduce_answer`). Every node a macro makes is
a gc node of the module, kept until the module's compile ends, and a template instance keeps its
quote's copy and a copy of every subtree spliced into it beside the code it returns, so a statement
emitted per production through a template costs the compile several times its own nodes.
`test_nodes_per_rule_bounded` bounds the nodes `[bison]` makes per checked production. A node built
for a production carries the rule's position in the user's file; a node of the two templates, and of
the driver, carries its template's line in `bison_macro.das`.

## The reclassify hook {#reclassify-hook}

`[bison(reclassify = fn)]` names `def fn(p : P) : int`, `P` the parser type: the hook re-decides
the kind of the token the driver holds after an action changed what that token means - a scope
closed by the reduce of an `if` whose `else` check read the next token, a scope opened by an empty
rule's action after the token past `{` was read. The held token is `p.lexer.tok`, where the lexer
left it: its kind, text and position. The hook reads them and whatever scope state the parser and
its lexer keep, without scanning; it takes the parser, not the lexer, because the scopes may live
in either. It changes nothing: its one effect is the kind it returns, and the call allocates
nothing. The driver's own state - the state stack and the value stacks, fields of the parse
context the driver works on (`ARCHITECTURE_STACKS.md#macro-stacks`), and the held terminal, a local
of the driver - is not in `P`, so a hook cannot reach it. The macro calls `fn(p)` with
the function's `var` parameter, so a `var` parameter compiles too; a hook that writes through it -
the tests' hooks log their calls - must leave the lexer's position and `p.lexer.tok` alone.

The call's moment is in the reduce step (`make_retag`): after the reduce function returns and the
goto state is written in its slot, before the step's `continue`, for every production that has an
action - `acts[prod]`, an emitted table of one flag per table production, read once per reduce -
when a token other than the end of input is held. With no token held there is nothing to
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

Without the argument `make_retag` emits nothing and no `acts` table exists: the reduce step is the
one above, with no read, no call and no branch. With it, every reduce gains the read of
`acts[prod]` and its test; the reduce of an action production then gains two comparisons of the
held terminal (`term != -1`, `term != eof`) and, when a token is held, the call and one comparison
of the returned kind with the token's; a changed kind costs the kind map's lookup and the
error-state reset.
