# dasBison Code Review Checklist

**Read `REVIEW_COMMON.md` (package root) first - its contract binds this checklist.** Architecture
docs: `ARCHITECTURE.md` and its companions `ARCHITECTURE_MACRO.md`, `ARCHITECTURE_STACKS.md`, `ARCHITECTURE_ERRORS.md` and
`ARCHITECTURE_READER.md`.

**A diff under `bison/` that adds a `require` of a module other than one under `bison/`, one under
`daslib/`, a builtin module the daslang executable registers itself (such as `strings` or
`math`), or - in `bison/bison_parser.das` and `bison/bison_macro.das` only - dasFlex's `flex/flex`,
or - in `bison/core_tables.das` only - the pinned core `daslr1/_pinned/lr1/lr1_core.das`,
is a defect** - the package is installed by `daspkg` into projects that load nothing else under
`modules/` but its one declared dependency, dasFlex.

**A diff that makes `daslr1/pin.json` name a commit, a source path or a blob id that
`python3 daslr1/check.py --repo <clone of the fork lookibed/daScript>` reports as wrong, or that
weakens `daslr1/check.py` or a run of it, is a defect** - change the dasLR1 core in the fork, then
replace the copy under `daslr1/_pinned/`, the core and the document it cites, and its record together; the suite and the workflow compare
the copy with the record only, never the record with the commit (`ARCHITECTURE.md#core-snapshot`).

**A diff that resolves a table cell more than one action claims by keeping one action and dropping
the others is a defect** - the cell keeps its first action in `action` and every other in `alt`,
keyed by the cell index (`ARCHITECTURE.md#conflicts`).

**A diff that makes `bison/bytes.das` read or write anything of the core but its public builder
(`LalrBuilder`, `term_id`, `rule_id`, `intern`, `add_production`, `term_sym`, `rule_sym`),
`build_lalr`, `lr_parse` and the fields of `LalrTables`, or that adds a byte, a byte class or a
byte set to `bison/lalr.das`, is a defect** - the byte layer is a front end over the integer core
(`ARCHITECTURE.md#byte-adapter`).

**A diff that keys items or (item, lookahead) pairs by a packing with a fixed field width for the
production, the dot or the lookahead is a defect** - integer terminals and long productions
overflow such a field silently (`ARCHITECTURE.md#item-key`).

**A diff that lets `build_lalr` return an empty `err` for a grammar in which a rule the root reaches
derives no terminal string, or a production names an undeclared symbol, is a defect**
(`ARCHITECTURE.md#well-formed`).

**A diff that makes the end of input anything but the last terminal id of `LalrTables` is a
defect** - every column layout, the byte adapter's included, assumes it
(`ARCHITECTURE.md#int-terminals`).

**A diff that makes `lr_parse` take an action from `alt`, or report `expected` other than through
the reduce chains from the stack, is a defect** (`ARCHITECTURE.md#driver`).

**A diff that changes a cell of `action` or `no_default`, or `consistent`, after
`set_default_reductions` without calling it again is a defect** - `defred` and `defaulted` go out
of step with the rows, and a sentence parses to another tree (`ARCHITECTURE.md#default-reductions`).

**The rules by which a driver holding no token chooses between a reduce and a read, and takes a
default reduction on a token it holds, have exactly two spellings: `lr_no_read_action` and
`lr_action` in `bison/lalr.das`, and the cell code `make_cell` generates, the no-token choice reaching
the driver only as `lr_no_read_action`'s answers the macro emits in `no_read`. A diff that changes one
spelling without the other, that adds a third, or that weakens `test_driver_matches_lr_parse`,
which holds the generated driver's reductions, accept and refusal to `lr_parse`'s over the same
tables, is a defect** - a default taken elsewhere parses a sentence to another tree, a read
decided elsewhere runs actions at another point of the lexer's input
(`ARCHITECTURE.md#default-reductions`, `ARCHITECTURE_MACRO.md#macro-driver`).

**A diff that makes `build_lalr` or anything it calls choose between the actions of a cell by
precedence, associativity or a default is a defect** - resolution is the precedence layer's, over
a copy of the tables (`ARCHITECTURE.md#precedence`).

**A diff that lets `resolve_precedence` take an action out of a cell without recording it in that
cell's `PrecCell` (`removed`, or `kept` for a default's loser), or resolve a cell by default
without counting it in `PrecReport.by_default`, is a defect** - the report is the only record
of what precedence and the default decided (`ARCHITECTURE.md#precedence`).

**A diff that changes the expected counts of `tests/c11_tests.das` (479 states, 98 classes, 2
conflicts on both paths) names the reason in its description** - they are dasLR1's own counts for
the same grammar.

**A diff that makes a `[bison]` function, or anything the code it generates calls, build or
resolve LALR tables when the program runs is a defect** - the macro builds them at compile time
and emits them as globals (`ARCHITECTURE_MACRO.md#compile-time-tables`).

**A diff that lets `[bison]` compile a grammar whose shift/reduce count is not its `expected` or
whose reduce/reduce count is not its `expected_rr` (zero when only `expected` is given), or accept
a grammar with a conflict no count names - any conflict without either, a shift/reduce one with
only `expected_rr` - without the compile warning, is a defect**
(`ARCHITECTURE_MACRO.md#compile-time-tables`).

**A diff that lets a `[bison]` grammar name a symbol that is neither a rule nor a token, or give
two names one token kind, without a compile error at the rule's line is a defect**
(`ARCHITECTURE_MACRO.md#macro`).

**A diff that lets two actions of one rule return different types, or a production pass on a
value of another type than its rule's, compile without an error at the rule's line is a defect** -
a value stack is typed by the first action of its class's least rule, and the rules a unit reduce
joins share it, so only the checks of action types tell a mismatch
(`ARCHITECTURE_MACRO.md#values`, `ARCHITECTURE_STACKS.md#unit-reduce`).

**A diff that makes a reduce of the generated driver, or a function it calls, test the production's
number on its way to the production's work - a comparison of `bison`prod`, a chain or a search of
such tests - is a defect** - a reduce reads its reduce-table entry at the production and calls it;
`test_reduce_reads_its_production` and the `dispatch_tests` count of `test_operation_counts` hold
that at zero (`ARCHITECTURE_MACRO.md#macro-driver`).

**A reduce function must pass each action argument as a local moved out of its slot, last symbol
first, or as the slot itself only for the kind `ARCHITECTURE_STACKS.md#value-slots` names - a value
of a never-finalized declared type, not declared as a reference; a call in the argument list, a token
or a finalized type passed in place, is a defect** - argument
evaluation order is not defined, two pops from one stack would swap, and a finalized value in its
slot and in the action would be owned twice (`ARCHITECTURE_MACRO.md#macro-driver`).

**A diff that makes the code `[bison]` generates call a function of `bison_parser` or a builtin, or
build a struct of `bison_parser`, by its bare name - rather than as `bison_parser::<name>`,
`$::<name>` or `builtin::<name>` - is a defect** - a function of the user's module with a matching
signature replaces a generic helper or builtin silently (`ARCHITECTURE_MACRO.md#macro-driver`,
`test_helpers_resolve_to_bison`).

**A diff that makes the generated driver, or a helper it calls, name `FlexLexer` or `FlexToken`,
or read a field of the lexer or its token the lexer contract does not name, is a defect** - another
lexer plugs in by those field names alone (`ARCHITECTURE_MACRO.md#lexer-contract`).

**A diff that makes a `[bison]` parse error without an `on_error` hook report a position, a token
name or an expected set other than the refused token's, the grammar's names, and the reduce chains'
set, or return without setting `failed`, is a defect** (`ARCHITECTURE_ERRORS.md#macro-errors`).

**A diff that makes the `[bison]` driver of a grammar no action of which calls `bison_refuse`, or
of one without `on_error` or `positions = true`, emit code for the feature it lacks is a defect** -
each costs nothing where unused (`ARCHITECTURE_ERRORS.md#action-refusal`,
`ARCHITECTURE_ERRORS.md#error-hook`, `ARCHITECTURE_ERRORS.md#stack-positions`).

**A diff that makes a `[bison(end_before = true)]` parse that ends before a token the end of input
can stand for build a refusal record, call the `on_error` hook, or count a refusal, or that makes a
refusal build a string the hook did not ask for (a token's name included), is a defect** - input
that parses refuses nothing, and a refusal's names are emitted once per grammar
(`ARCHITECTURE_ERRORS.md#end-before`, `ARCHITECTURE_ERRORS.md#macro-errors`;
`test_end_before_counts`, `test_end_before_allocates_nothing`, `test_refusal_builds_no_name`).

**A diff that makes the generated driver write read-time positions (`saved_at`) without an
`on_error` hook that reads them, or with `positions = false`, is a defect** - the position stack
itself is kept for every grammar an action of which refuses, whatever position its refusals name
(`FOLLOWUP_LEDGER.md`, "no position stack for explicit-position refusals")
(`ARCHITECTURE_ERRORS.md#stack-positions`, `test_positions_only_where_read`).

**A diff that makes a global the generated driver reads hold its value only after an `[init]`
function has run is a defect** - a global initializer or an `[init]` of the grammar's module or of a
module that requires it may parse before any `[init]` runs; a generated global is initialized by its
own initializer, or, when its initializer would be an initialization loop (the reduce table), filled
at a parse's start while empty (`ARCHITECTURE_MACRO.md#macro-driver`, `test_parse_at_module_start`).

**A diff that makes the generated driver, or a helper it calls, pass an array a call returns
straight into another call's argument list is a defect** - daslang frees no such temporary, so
every refusal would leak it (`ARCHITECTURE_ERRORS.md#macro-errors`, `test_refusal_frees_expected`).

**A diff that makes the `[bison]` driver allocate on a parse no deeper than an earlier parse of the
same function over the same context - a parse started inside an action over its outer parse's
context, which runs on a fresh context of its own, excepted - or lets a parse read a slot an
earlier one left above its tops, is a defect** - the driver's stacks are kept between parses in a
parse context and a parse starts by resetting its integer tops (`ARCHITECTURE_STACKS.md#macro-stacks`).

**A diff that makes the generated driver move, copy or clear a kept stack per parse, or push, pop,
emplace or resize an array per shift or reduce anywhere but in `bison_grow` behind a slot past the
stack's length, is a defect** - every stack is written in place under an integer top, so a parse's
start costs a fixed number of stores whatever the number of stacks, and a shift or reduce is stores
and reads; `test_operation_counts` pins the slot counts and a warm parse's zero `stack_grows`
(`ARCHITECTURE_STACKS.md#stack-tops`, `ARCHITECTURE_STACKS.md#value-slots`).

**A diff that makes the perf lint report a finding in the generated driver of a `hot_path` grammar
over a lexer and actions that allocate nothing is a defect, and a helper the driver calls on the
per-token path must not carry `[cold_path]`** - the driver's per-token path allocates nothing and
the lint is what says so, `[cold_path]` being only for the helpers a failing parse calls;
`test_driver_hot_path_lint` holds the driver at zero findings beside a reported control
(`ARCHITECTURE_STACKS.md#stack-tops`).

**A reduce must write its value in slot `depth` only after the action returns, and no code may read a
slot after its reduce** - the left-hand side's slot is the right-hand side's first, so an earlier
write overwrites the first argument, and a slot passed in place may hold what the action wrote through
its parameter (`ARCHITECTURE_STACKS.md#value-slots`).

**A return path of the generated driver must release the context's in-use mark
(`make_release`), and a new return path must come with an allocation-count row of a good parse after
it** - a path that skips it leaves the mark set and every later parse over the context runs on a
fresh one (`ARCHITECTURE_STACKS.md#macro-stacks`).

**A diff that gives a front end - the `%bison~` reader or a new one - its own table builder,
precedence resolution or driver, rather than handing its grammar to `[bison]`'s back end, is a
defect** - both forms of a grammar must give the same tables, values and errors
(`ARCHITECTURE_READER.md#reader`).

**A diff that makes `bison_reader_source` put a line of its output anywhere but on the line of the
text it came from, or makes the reader's text end anywhere but at the first `%%`, is a defect** -
the output holds the text's lines, the closing `}` on the `%%` line, and diagnostics land on the
wrong line otherwise (`ARCHITECTURE_READER.md#reader`).
