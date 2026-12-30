# dasBison architecture

This document follows `ARCHITECTURE_COMMON.md` (a copy sits at this package's root). dasBison is a
pure daslang parser generator: LALR(1) tables over integer terminals, a byte-class front end on top
of them, a deterministic driver, and the `[bison]` macro, which builds the tables at compile time
and generates a typed parser over a dasFlex lexer or any lexer with its field names, and the `%bison~` reader, its yacc-like text form.
The core (`lalr`, `prec`, `bytes`,
`grammar_text`) depends on `daslib/` alone; `bison_parser` and `bison_macro` also depend on
dasFlex's runtime module `flex/flex`, the only package dasBison requires. `core_tables`, which `bison_macro` requires,
also requires the pinned dasLR1 core, a file of this package (`#core-snapshot`).

## File charters

- `bison/lalr.das` - the core: `LalrBuilder` (`term_id`, `declare_terms`, `rule_id`,
  `add_production`, `term_sym`, `rule_sym`; `intern`, the name table under `term_id`, `rule_id`
  and the byte adapter's rules), `build_lalr` and its result `LalrTables`, the conflict report
  (`describe_conflicts`, `describe_conflict`, `describe_cell`, `cell_actions`, `describe_prod`, `describe_action`), the default reductions
  (`DefaultReduction`, `set_default_reductions`, `lr_action`), the driver (`lr_parse`, `LrParse`),
  and `lr_expected`, the expected-set walk over flat tables that `lr_parse` and a `[bison]`
  parser both call. Knows nothing of bytes or text. `LalrBuilder.prec_terms` and `prec_prods`
  hold the precedence declarations; only `bison/prec.das` writes or reads them.
- `bison/core_tables.das` - `build_lalr_core`, `build_lalr`'s contract over the pinned dasLR1 core (`#core-adapter`), and `compare_builders`,
  the difference of the two builders' tables in words (`#builder-option`).
- `bison/prec.das` - the precedence layer: the declarations (`prec_left`, `prec_right`,
  `prec_nonassoc`, `prec_of_production`), `resolve_precedence` and its `PrecResult` /
  `PrecReport` / `PrecCell`, and `format_report`. Reads the core's tables, never builds them.
- `bison/bytes.das` - the byte adapter: `GrammarBuilder` over byte sets (`sym_byte`, `sym_bytes`,
  `sym_rule`), the byte partition, `build_grammar` and its result `Grammar` (`byte_class`,
  `nclasses`, the core's `tables`), and `byte_terms` / `lr_parse_bytes`.
- `bison/grammar_text.das` - grammars as yacc-like text: `parse_rhs` (`TextRhs`, `TextSymbol`),
  `grammar_from_text` from `TextRule`s and `TextPrec`s into a `TextGrammar` (the core's builder,
  the token kind of every terminal), `conflict_warning` and `conflict_mismatch`, and the lexing both text front ends share
  (`quoted_char`, `is_name_start`, `is_name_char`), so a quoted character or a name reads the same
  in a right-hand side and in `%bison~` text. Emits no code.
- `bison/bison_parser.das` - what a generated parser runs on: `ParserStatus`, `Parser` (the
  dasFlex parser), `parser_open`, `text(lx, token)`, and the helpers the driver calls (`bison_grow`,
  `bison_expected`, `bison_default_text_at_read`, `bison_error_at`, `bison_lexer_failed`), `bison_terminal`, the kind map's rule the
  driver writes at its sites and the error hook's `bison_substitute` calls, the decoder of
  the packed tables a module's globals start from (`bison_int_table`), an action's
  `bison_refuse`, and the `on_error` hook's `BisonRefusal` and `BisonAnswer`. Builds no tables.
- `bison/bison_walk.das` - the `typeinfo` macro `bison_field_drops`: the fields of a struct its
  generated finalizer deletes, as the drops `bison_drop_value` makes when it walks a struct
  (`ARCHITECTURE_STACKS.md#value-drops`). `bison_parser` requires it publicly; it requires no module of
  the package.
- `bison/bison_macro.das` - the `[bison]` function annotation: reads the body's calls, builds and
  resolves the tables, packs the int tables (`bison_pack_ints`), and emits the globals, the action
  functions and the driver. Holds no runtime code the generated parser calls. Its design, and the reader's: `ARCHITECTURE_MACRO.md`;
  its driver's stacks: `ARCHITECTURE_STACKS.md`; its errors: `ARCHITECTURE_ERRORS.md`.
- `bison/bison_reader.das` - the `%bison~` reader: `bison_reader_source` (the text into the source
  of a `[bison]` function, `BisonReaderOutput`) and the `BisonReader` reader macro. Builds no
  tables and no AST; `bison_macro` requires it publicly, so `require bison/bison_macro` brings it.
- `tutorials/` - one runnable page per topic; `01_calculator.das` is the macro's walk-through,
  `02_bison_reader.das` the same calculator as `%bison~` text.
- `tests/` - the package's tests; `tests/_grammar_c11.das` is the C11 grammar fixture (the
  owner's probe grammar, its productions folded into `add_production` literals), which dastest
  skips as a test for its leading `_`, as it skips the other shared helpers (`_compile_issues`,
  `_bison_run`, `_lalr_fixtures`, `_python_check`, which runs a python script of the package).
- `stand/` - the speed figures of the C grammar and what they rest on, for no parser to load. `cells.tsv`
  holds one row per table cell of two bases: the present one, each of whose tables is one session, and the
  previous one, on older commits, whose tables the README keeps apart; `notes.tsv` holds a note per base or table.
  `gen.py` writes the README's stand section from both and refuses a filled cell that lacks its evidence or
  differs from its record, and a note that names no arm of its table's record; `fill_base.py` fills the present base
  from its three sealed records and refuses a run that does not count; `pairs.py` says whether a sealed run counts -
  quiet, whole, each arm with a twin in step with it - and reads the paired ratio of two drives out of one.
  `records/<id>/` holds three files of a sealed record: its manifest, the sha256 of each original file, `redacted.json`, which `sealed.py` generates from the
  original without the paths and the host name of the machine that ran it, and the sha256 of that summary; the check
  compares them with the original where that is present. The scripts are python3 with its standard library;
  `test_stand.py` holds them, and `tests/stand_tests.das` runs it.
- `daslr1/` - a pinned copy of the shared dasLR1 core and what holds it to its commit (`#core-snapshot`). `_pinned/`
  holds the copied files and nothing else; `pin.json` is the record; `check.py` compares them (python3 with its standard
  library); `test_check.py` holds the check, and `tests/daslr1_snapshot_tests.das` runs it.

## Integer terminals {#int-terminals}

A terminal is an integer id `0 .. n-1`, declared by name (`term_id`) or by count
(`declare_terms`). `build_lalr` appends one more terminal, `<end>`, so the end of input is the last
id (`LalrTables.eof = nterms - 1`) and gets an ordinary column: `action[state * nterms + term]`.
A right-hand-side symbol is an `int`: a terminal id as itself, a rule `r` as `-(1 + r)`. The
augmented start `<start> ::= root` is production 0 and the last rule id. A token stream from any
lexer - a `dasFlex` scanner, a hand-written one - is an array of these ids, so the core never
sees the shape of the input.

## The byte layer is an adapter {#byte-adapter}

A byte grammar's terminals are byte sets. `build_grammar` partitions the 256 byte values into
the finest classes every set of the grammar is a union of (the same refinement dasLR1 runs,
numbered in byte order), declares class `c` as core terminal `c`, and declares every rule of the
byte grammar under the same id. A set that is one class is that terminal in place; a set that
spans several becomes a fresh rule `<setN>` with one production per class, shared by every use
of the same class set and added just before the first production that uses it. Everything then
goes through the core's public builder, and the tables the adapter returns are the core's own.
The adapter is a front end, not a second builder: one LALR implementation serves token grammars
and byte grammars, and a fix to the construction reaches both. The C11 gate shows the two paths
agree: the probe grammar builds to 479 states and 2 conflicts both through 98 byte classes and
with one integer terminal per token.

## The pinned copy of the dasLR1 core {#core-snapshot}

`daslr1/_pinned/lr1/lr1_core.das` is the shared dasLR1 core as one commit of the fork lookibed/daScript holds it,
`daslr1/_pinned/ARCHITECTURE.md` is the document its `[arch]` annotations cite, from the same commit, and
`daslr1/_pinned/LICENSE` is the license of that tree, under which the copy is redistributed. The original
lives and changes only in the fork; the copy exists because the daslang a user installs the package into need not
have a dasLR1 with declared terminals, state kernels and builds that keep no heap. `bison/core_tables.das` alone requires it, by path, and `.das_module` registers no path to it.
`daslr1/pin.json` names the commit, and per file its path there and its git blob id.

The copy is the module `lr1_core`, and the pinned commit differs from the fork's commit 2746952d8a (branch `daslr1-core`)
by the module line alone: a daslang may ship its own module `lr1`, and one program cannot hold two modules of one name.
The file is named after the module, since a require by path takes the module's name from the file's.

`daslr1/check.py` has two strengths. Alone it proves that the copy is what the record says, no file missing or extra;
the suite and the workflow `.github/workflows/core-snapshot.yml` run it so, with nothing but this repository. It cannot
see a record that names blob ids the commit does not hold. With `--repo <git dir of the fork>` it also reads the
commit's tree and compares the record with it, and the two together say that the copy is the commit's bytes. File
modes are not compared: a blob id holds none, and the file is read, never run.

Of dasLR1's own files the snapshot holds these two, laid out as in the fork, so that the core's citations of `../ARCHITECTURE.md` resolve.
Some sections of that document only files outside the copy cite; the `_` that starts the folder's name keeps the lint's folder walks
out of it, so they are not this package's findings. `.gitattributes` keeps a checkout from changing line ends.

## Tables from the pinned core {#core-adapter}

`build_lalr_core(gb, root, policy)` hands the builder's grammar to the core and lays the result out as `LalrTables`. Terminal,
rule and production numbers go through unchanged, and the core numbers states and orders kernel items as `build_lalr`
does, so both return the same `goto_nt`, `prods`, `kernels` and the same set of actions in every cell. The core leaves
open what the adapter chooses: the end of input is the last terminal, named `<end>`; a cell holds its shift first and then its
reduces by ascending production; `conflicts` counts cells and `first_conflict` names the lowest with its second action;
`consistent` is read off the raw row, and the default reductions are `set_default_reductions`'. `build_lalr` keeps the
order its walk meets the reduces and the conflicts in, so on a grammar with conflicts the raw `action`, `alt`, `defred`, `defaulted`
and `first_conflict` of the two can differ. After `resolve_precedence`, which sorts the reduces, no field differs.

The core tells a grammar over declared terminals from one over bytes by `over_terms`, which the adapter always sets, so a builder that
declares no terminal gets one column, the end of input. Neither the core
nor the adapter keeps heap of a build once its tables are deleted. The core refuses, by text, a grammar whose action or goto table would
pass 2147483647 cells; `build_lalr` does not count them. The byte layer builds with `build_lalr`, `[bison]` with the builder it is asked for.

## The builder option {#builder-option}

`[bison(builder = "dasLR1")]` builds with `build_lalr_core`, `"lalr"` or no `builder` with `build_lalr`. `builder_check = true`
builds with both and compares them before the refusal and the conflict counts are looked at: the raw tables, a cell as a set of
actions, then the resolved tables exactly. The first difference, by state and symbol, fails the compile; the tables used
are `builder`'s. What each builder chooses for itself in raw tables, the order in a cell and `first_conflict`, is a log line and
not a style warning, which fails a compile. Raw `defred` and `defaulted` follow that order and are compared resolved.
`%bison~` text has no spelling for either option.

## Item keys {#item-key}

An LR(0) item (production, dot) gets a dense id: `item_base[p] + dot`, where `item_base` sums
`length(rhs) + 1` over the productions before `p`. An LR(1) key is
`int64(item) * (nterms + 1) + lookahead`, with lookaheads `0 .. nterms` (`nterms` itself is the
propagation marker `#`). The multiplier is the real alphabet width, so no field has a fixed
width: with any item count that fits in `int` and any terminal count, the key stays below 2^62.
A packing like dasLR1's (`(prod * 4096 + dot) * 1024 + la`) collides once a production passes
4096 symbols or a grammar passes 1023 terminals, which integer terminals reach easily. State
identity is the sorted list of kernel item ids.

## Lookaheads and tables {#lookaheads}

LR(0) kernels, then LALR(1) lookaheads by spontaneous generation and propagation (the dragon
book's 4.7.5): each kernel item's closure is taken once with the marker `#`. The table step
reuses the same marker closure: a completed item whose lookahead is a terminal reduces on it, and
one whose lookahead is `#` reduces on every lookahead of its kernel item.

## Conflicts are kept {#conflicts}

A cell more than one action claims is not an error and is not resolved. Shifts are written
first, so the cell's first action - a shift when there is one - stays in `action` and every other
action goes to `alt[cell]`, without duplicates. `conflicts` counts the cells, `first_conflict`
names the first, `describe_conflicts` lists each with all its actions. Precedence and
associativity are not part of the core: the precedence layer chooses among a cell's actions
only because none was dropped (`#precedence`).

## Well-formed grammars {#well-formed}

`build_lalr` sets `err` and builds no tables when the root is not a rule, a production names an
undeclared terminal or rule, or a rule the root reaches derives no terminal string (a rule with
no production included). The last is the error dasLR1 reports, with the same text, naming the
first such rule; `err_rule` holds its name, so a front end places the error at the rule's line. A rule the root never reaches is not checked: a grammar keeps its helpers.

## The driver {#driver}

`lr_parse` runs one stack and takes the primary action of a cell (`action`, never `alt`), which is
the shift in a shift/reduce cell - the dangling `else` binds to the inner `if`. It runs no
actions and its tokens' kinds are fixed, so re-deciding a held token's kind after an action is the
`[bison]` driver's alone (`ARCHITECTURE_MACRO.md#reclassify-hook`), as are an action's refusal
and the `on_error` hook (`ARCHITECTURE_ERRORS.md`). Holding no
token, it takes `lr_no_read_action` - a defaulted state's reduce, below the reduce bound - and
otherwise reads one; on a held token it takes the action through `lr_action`, so a default
reduction applies on a token with no action of its own (`#default-reductions`). `LrParse.reads`
records, per reduction, how many tokens (the end of input counted) had been read when it ran. On
a refusal it reports the token position, the state and the refused terminal, and the expected terminals: every
terminal that some reduce chain ends in a shift or accept for, from the stack the refused token was
read on. An LALR state merged from several contexts reduces on a token none of them takes, so the
stack at the refusal has lost terminals that were valid when the token was read; before each reduce,
`lr_keep_popped` keeps the read-time states the reduce removes, and `lr_stack_at_read` rebuilds that
stack. A `[bison]` driver keeps the popped states as `lr_keep_popped` does, written into its loop, and calls `lr_expected` through `bison_expected`,
since the user's module sees only `bison/bison_parser`. The list is exact and not just the nonzero
cells of a state. `LR_MAX_REDUCES` bounds the reductions between two shifts, so a cyclic grammar's
primary actions cannot loop; at the bound the driver reads a token if it holds none, so every
refusal names a token and its expected set.

## State items {#state-items}

A state is the set of items its kernel names: the items the start or a goto made, the dot just
past the symbol the parser shifted or reduced into it. Their closure adds only dot-0 items, which
say what may start next, not what is being parsed. `build_lalr` keeps each state's kernel in
`kernels` as (table production, dot) pairs; `state_items(t, s)` returns them and `describe_item`
words one as `expr ::= expr '+' . term` (a final dot as ` .`). A refused token's read-time top
state therefore names the construct the token ended - what a production parser's error needs
(clang's `expected ';' after expression`). The `[bison]` macro emits the words, not the pairs: with
`state_items = "name"` the module gets the private global `name : array<array<string>>`, per state
its kernel items in words, which the `on_error` hook reads by `r.read_states`' top; a grammar that
does not ask gets no global and no other code. The C layer classifies states on the error path
from those words (the left-hand side before ` ::=`, the symbol after the dot), so the emitted data
is the one table it reads and nothing per shift or reduce.

## Default reductions {#default-reductions}

A default reduction is the reduce a state takes on every lookahead that has no action of its
own; it is bison's `%define lr.default-reduction`, with bison's three values as
`DefaultReduction`. `build_lalr(gb, root, policy)` sets it, `most` when no value is given (bison's
default for LALR), and `resolve_precedence` sets it again on its copy under the input's value,
since resolution changes the rows.

- A state is consistent when it has no terminal shift and completes exactly one production
  (bison's `state_lookaheads_count` in `src/lalr.c`). `LalrTables.consistent[s]` holds that
  production, else -1. It is a property of the LR(0) state, taken before precedence: a state whose
  shift precedence takes out stays inconsistent. A state that completes production 0 is never
  consistent: that reduce is the accept, made on the end-of-input column, and is bison's shift of
  `$end` - which bison reads too.
- `most`: a consistent state's production; in any other state the reduce that most cells of its
  row take, the lowest production on a tie (bison's `action_row` in `src/tables.c`, whose reduces
  come in rule order). A state whose row has no reduce has none.
- `consistent`: a consistent state's production; no other state has one.
- `accepting`: no state has one. Bison's accepting state (`$accept: root $end .`) is reached by
  reading `$end`; here the accept is the action on the end-of-input column, read the same way, so
  the driver reads before every action.

`defred[s]` is the production, -1 for none. `defaulted[s]` is true when every cell of the row is
empty or that same reduce and none is in `no_default` - bison's `YYPACT_NINF` row, which its
`yacc.c` reduces at `yydefault` without calling `yylex`. A driver holding no token takes
`lr_no_read_action`: in a defaulted state, below `LR_MAX_REDUCES` reduces since the last shift, the
reduce by `defred` without reading; else 0, and the driver reads. On a held token it takes
`lr_action`: the cell's action, else the default reduce when the cell is empty, else an error.
`no_default` holds the cells a `%nonassoc` tie made errors: bison keeps such a cell an explicit
error beside a default.

What moves, and what does not:
- Whether a reduce runs before the next token is read depends on the path, not the state: it
  does exactly when the driver holds no token, i.e. every state since the last shift was
  defaulted. `S: t X; X: n | n l r` on `t n`: `S ::= t X .` is defaulted, but `X ::= n` reduced
  in a state that shifts `l`, so the end of input is already held when `S ::= t X` runs. After a
  statement whose states since its last shift are all defaulted, the lexer has given N tokens,
  not N + 1. An action the lexer must see for the next token needs every state between it and
  the previous shift defaulted; `defaulted` says which are.
- Under `most` and `consistent` the reduces of defaulted states pending since the last shift, and
  their actions, run before the lexer is called again - before a lexer error is reported as well
  as before a refusal.
- Under `most` a token with no action in an inconsistent state is reduced on until a state with no
  default refuses it. A token kind the grammar does not know is such a token: it has no column, so
  `lr_action` takes it (`term` negative) by the state's default alone, as bison takes its undefined
  symbol, and `lr_parse` hands it a terminal outside the table the same way. Error detection moves later by reductions only, never by a shift: a default
  reduce on a token leads to a shift of it only if the token is in the reduce's LALR lookahead,
  and then the cell has the reduce of its own. So the refused token, its position, and the
  expected set - the reduce chains from the read-time stack (`#driver`) - are the same under all
  three values; `LrParse.state` and the reductions before the refusal are what change.
- An accepted sentence reduces the same productions in the same order under every value.

The `[bison]` generated driver applies the same rule from the emitted `no_read` (`lr_no_read_action`'s
answer per state, which the macro evaluates), `defred` and `no_default`, `lr_action`'s rule written into
its loop (`ARCHITECTURE_MACRO.md#macro-driver`).

## The precedence layer {#precedence}

`bison/prec.das` resolves conflicts after `build_lalr`, the way yacc does, from declarations kept
in the builder. Each `prec_left` / `prec_right` / `prec_nonassoc` call gives its terminals the next
level, so a later call binds tighter. A production takes the precedence of its last terminal, or
of the terminal `prec_of_production` names (`%prec`); a production whose last terminal has no level
has none. `resolve_precedence(t, gb)` walks the conflicting cells in index order; in each, every
reduce (by ascending production) is held against the cell's shift while a shift remains:

| shift on `a`, reduce by `p` | result |
|---|---|
| `prec(p) > prec(a)` | reduce; the shift goes |
| `prec(p) < prec(a)` | shift; the reduce goes |
| equal, `a` is `%left` | reduce |
| equal, `a` is `%right` | shift |
| equal, `a` is `%nonassoc` | error: the cell gets action 0, every action goes |
| `a` or `p` has no level | kept for the default |
| no shift (reduce/reduce) | kept for the default; precedence is never used |

A cell left with one action is resolved by precedence. A cell left with more is unresolved: yacc's
default picks the shift, or else the production that comes first in the grammar, and the cell
still counts as a conflict - its losers stay in `alt`, `conflicts` counts it, and the report lists
it in `bison -v`'s words (`State N conflicts: K shift/reduce, M reduce/reduce`, then each action,
the losers in brackets). The counts are bison's: one shift/reduce for a cell with a shift and a
reduce, one reduce/reduce for each reduce past the first. Every action that leaves a cell is in
that cell's `PrecCell.removed`.

The result is a copy: the input tables keep every action, so the same build serves another set of
declarations, `describe_conflicts` still shows what the grammar itself leaves open, and
resolution is a function of (tables, declarations) rather than a mutation whose history is lost.
The copy is an ordinary `LalrTables`: `lr_parse` reads it unchanged, and an error cell refuses its
terminal with the expected set the reduce chains compute (`#driver`).
