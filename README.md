# dasBison

A parser generator for [daslang](https://daslang.io/): LALR(1) tables over integer terminal ids, a
byte-class front end over the same core, a deterministic driver, and a `[bison]` macro that builds
the tables when the module compiles and turns a function into a typed parser over a
[dasFlex](https://github.com/lookibed/dasFlex) lexer, or any lexer with the same field names.

```das
options gen2
require flex/flex_macro
require bison/bison_macro
require strings

enum CTok {
    NUM = 256           // punctuators need no member: the lexer emits their byte
}

[flex]
def calc_lex(var lx : FlexLexer) : bool {
    rule("[0-9]+(\\.[0-9]+)?") {
        lx |> emit(CTok.NUM)
    }
    rule("[\\-+*/()]") {
        lx |> emit(first_character(text(lx)))
    }
    rule("[ \\t\\r\\n]+") {
    }
}

[bison(tokens = CTok, lexer = calc_lex)]
def calc(var p : Parser) : float {
    prec_left("+", "-")                 // yacc order: a later line binds tighter
    prec_left("*", "/")
    rule("expr", "expr '+' expr") <| $(a : float; b : float) : float {
        return a + b
    }
    rule("expr", "expr '-' expr") <| $(a, b : float) => a - b
    rule("expr", "expr '*' expr") <| $(a, b : float) => a * b
    rule("expr", "expr '/' expr") <| $(a, b : float) => a / b
    rule("expr", "'(' expr ')'") <| $(e : float) => e
    rule("expr", "NUM") <| $(t : FlexToken) => to_float(text(p.lexer, t))
    root("expr")
}

[export]
def main() {
    var p : Parser
    parser_open(p, "(1 + 2) * 3", "input.txt")
    let v = calc(p)                     // 9
    if (p.failed) {
        print("{p.err}\n")              // input.txt:1:4: unexpected ..., expected one of: ...
    }
}
```

- A right-hand side is text: a rule's name, a member of the `tokens` enum (its value is the kind),
  a quoted character (the token whose kind is that byte), `""` for epsilon, a trailing `%prec NAME`.
  `prec_left` / `prec_right` / `prec_nonassoc` take token names or characters; `root` defaults to
  the first rule.
- The action's arguments are the values of the symbols that carry one, in order - rules that yield,
  and named tokens as their token, a `FlexToken` (`text(p.lexer, t)` is its text) - or none at
  all. A rule's type is what its actions return; a rule with no action passes its one value on; a
  rule whose actions return nothing yields no value. The root's value is the function's result.
- A value the driver lets go - left on a stack by a failed parse, overwritten by the next parse,
  read by an action without being moved on - is deleted only when its type cannot be copied and
  its `delete` frees only what it owns (`typeinfo is_safe_to_delete`): arrays, tables, strings in
  containers, iterators, and structs, tuples and variants of them. A value that holds a raw
  pointer, a lambda or a class pointer, or is copyable, is never deleted by the driver; its pointees
  stay the actions' to free.
- A conflict precedence leaves to yacc's default is a compile warning in `bison -v` words - a style
  warning in a module that requires `daslib/style_lint`, a log line otherwise.
  `[bison(expected = N)]` is yacc's `%expect`: the grammar must have exactly `N` shift/reduce
  conflicts and no reduce/reduce one, or the compile fails with bison's counts
  (`expected 1 shift/reduce conflicts, found 2`) and the cells. `[bison(expected_rr = N)]` is
  bison's `%expect-rr`: exactly `N` reduce/reduce conflicts, each won by the production written
  first, or the compile fails the same way.
- `[bison(default_reduction = "most")]` is bison's `%define lr.default-reduction`: `most` (the
  default), `consistent` or `accepting`. Under `most` and `consistent` a state whose only action is
  one reduce reduces without asking the lexer. An action runs before the next token is scanned
  exactly when every state since the last shift was such a state - then a name it declares is
  seen by the lexer at that token; a reduce in a state that also shifts reads the next token
  first (`S: t X; X: n | n l r` on `t n`: `S ::= t X` runs with the end already read).
- `[bison(builder = "dasLR1")]` builds the tables with the package's pinned copy of the dasLR1 core, `"lalr"` (the
  default) with the package's own builder; the parser is the same. `[bison(builder_check = true)]` builds with both, fails the
  compile at the first difference and logs what differs before precedence only in order or wording. `%bison~` text takes neither.
- `[bison(reclassify = fn)]` re-decides the held token after an action: `def fn(var p) : int`
  returns the kind of `p.lexer.tok` as the parser's scopes now have it (a name an action declared
  or a closed scope removed), and the driver goes on with that kind. It is called after every
  action that runs while a token other than the end of input is held, never after a shift.
- A refused token sets `p.failed`, `p.line`, `p.col` and `p.err`
  (`file:line:col: unexpected TOKEN, expected one of: a, b, c`) and the function returns the default
  value. Walk-through: `tutorials/01_calculator.das`.
- An action refuses the parse with `bison_refuse(p, "text")` - bison's `YYERROR`, with no error
  recovery: the action ends at the call, no statement after it runs, its value is not kept, and
  the parse stops; `p.err` is `file:line:col: text`, the file the one the symbol's token came from, at the
  production's first symbol, at its `k`-th symbol with `bison_refuse(p, "text", k)` (bison's
  `@k`), or at `bison_refuse(p, "text", t.line, t.col)`; a call outside an action - in a helper,
  or in a block, lambda, generator or match arm inside the action - fails the compile, and so
  does a call that is not a statement of its own (an argument, a returned value, a call in a
  `finally`). A statement after an unconditional call in an action without a value never runs,
  and the lint reports it as `LINT001` unreachable code.
- `[bison(on_error = fn)]` words a refused token: `def fn(p; r : BisonRefusal; expected : block<() :
  array<int>>) : BisonAnswer` gets the token's terminal and name, the state stack it was read on
  (its symbols' positions too with `positions = true`, or when an action refuses unless
  `positions = false` says the hook reads none - **a hook that reads them under `positions = false`
  still compiles and gets an empty `r.read_positions` and `int2(-1, -1)` from `bison_position_at`**;
  `bison_file_at(r, depth)` names the file of each position, which an answer placed there passes as
  its `file`; an answer without one prints the lexer's file)
  and the stack now, whether the end of input
  is expected (`r.takes_end`, one walk; false at the reduce bound), and the expected set when it asks; it answers a text and a position, or the
  end of input in place of the token - the parse then accepts what it read and leaves the token in
  `p.lexer.tok`, `p.pending` for the next parse - or another kind for it. Not called for a lexer error or an action's refusal.
  `r` is the parse context's record, rewritten at each refusal - without allocating once the context
  is warm; a refusal deeper than earlier ones allocates. A token kind the grammar does not know is
  named from names emitted once per kind, so naming it builds no string. A hook copies what it keeps
  past its return.
- `end_before = true` ends a parse before a token its state cannot take when the end of input can be
  taken in its place - what a hook answering `end_input` on `r.takes_end` does, decided from the
  tables with no refusal record and no hook call: a parser that reads one construct out of a longer
  stream ends each construct without refusing. The token stays in `p.lexer.tok` with `p.pending`
  set; with `counters` a parse that accepts so counts as `ends_before`. A state that then cannot take
  the end of input fails the parse at the original token with the default message, hook or no hook:
  `end_before` is a hook that answers `end_input` on `r.takes_end`, so a refusal after the
  substitution is worded by the driver's default text at the original token and the hook is not
  called; a hook that wants to word that refusal does not use `end_before`.
  Every other refusal is as without it.
- The driver's stacks outlive a parse, so a parse no deeper than one before allocates nothing in
  the driver, and it writes them in place under one integer top; `stack_reserve = N` reserves them;
  `func_with(p, make_func_stacks(N))` uses your own. After a panic out of an action, call
  `func_release()` (or `release_func_stacks(ctx)`) in your `recover` so the next parse reuses them.
- `counters = true` counts the driver's operations - loop turns, table reads, shifts, reductions,
  stack slot reads and writes, stack growth, refusals - into `ctx.counts[int(BisonCount.<name>)]` of the parse context,
  for a test that pins the work per token; without it the driver has no counting code.
  `counted = "name"` adds a second parse function `name` over the same rules with counters on, for a
  test of the grammar you ship.
- Another lexer plugs in by field names, its tokens unconverted: the function takes any struct
  with `ParserStatus`'s fields (`failed : bool`, `err : string`, `line`, `col : int`) and a `lexer`
  that `lexer = scan` advances - `scan(var lx) : bool`, the token in `lx.tok` (`kind : int`,
  `line`, `col : int`, and any fields of its own), `lx.failed : bool`, `lx.err : string`,
  `lx.line`, `lx.col : int` and `lx.file : string` for an error. The token is a plain value - the
  driver copies each one it shifts, so an array field is a compile error, as is a `kind` of an
  enum type. An action takes the token as that type: `struct MyParser : ParserStatus { lexer :
  MyLexer }`, then `rule("e", "NUM") <| $(t : MyToken) => t.value`. `%bison~` still writes
  `var p : Parser`, so another lexer goes through `[bison]` only.

The calculator as yacc-like text, with a unary minus - `%bison~` at module level writes a `[bison]`
function like the one above:

```das
%bison~ calc : float, tokens = CTok, lexer = calc_lex
%left '+' '-'
%left '*' '/'
%right UMINUS
%expect 0
%rules
expr : expr '+' expr          { $$ = $1 + $3 }
     | expr '-' expr          { $$ = $1 - $3 }
     | expr '*' expr          { $$ = $1 * $3 }
     | expr '/' expr          { $$ = $1 / $3 }
     | '-' expr %prec UMINUS  { $$ = -$2 }
     | '(' expr ')'           { $$ = $2 }
     | NUM                    { $$ = to_float(text(p.lexer, $1)) }
     ;
%%
```

- The header names the parser, its result type, the token enum and the lexer. Before `%rules`:
  `%left` / `%right` / `%nonassoc`, `%expect N` (the annotation's `expected`), `%expect-rr N`
  (its `expected_rr`),
  `%define lr.default-reduction VALUE` (the annotation's `default_reduction`), `%start NAME` (else the first rule is the root),
  `%type <Type> names`. The text ends at `%%`.
- `$n` is the n-th symbol of the right-hand side, quoted characters counted; reading one that
  carries no value is a compile error. `$$ = value` returns the rule's value. The root's type is the
  header's; another rule an action reads by `$n` needs `%type`.
- The reader's errors, `[bison]`'s errors at a rule and daslang's inside an action point at the line
  of the text. Walk-through: `tutorials/02_bison_reader.das`.

The core runs without the macro:

```das
options gen2
require bison/lalr

[export]
def main() {
    var gb : LalrBuilder
    let plus = term_id(gb, "+")
    let id = term_id(gb, "id")
    let e = rule_id(gb, "E")
    add_production(gb, e, [rule_sym(e), term_sym(plus), term_sym(id)])
    add_production(gb, e, [term_sym(id)])
    let tables <- build_lalr(gb, e)
    print("{tables.nstates} states, {tables.conflicts} conflicts\n")
    let r <- lr_parse(tables, [id, plus, plus])
    if (!r.ok) {
        print("{r.err} at token {r.pos}, expected {r.expected}\n")
    }
}
```

- Terminals are `0 .. n-1`, declared by name (`term_id`) or by count (`declare_terms`); the end
  of input is the next id (`tables.eof`). Rules are named (`rule_id`); a right-hand side mixes
  `term_sym(t)` and `rule_sym(r)`; an empty one is an epsilon production.
- `tables.action[state * nterms + term]`: 0 error, `1 + s` shift, `-(1 + p)` reduce by
  `tables.prods[p]`, `LALR_ACCEPT`. `tables.goto_nt[state * nrules + rule]`.
- A conflicting cell keeps all its actions: the first in `action`, the rest in `alt[cell]`;
  `conflicts`, `first_conflict` and `describe_conflicts(tables)` report them. The core resolves
  nothing; `bison/prec` does (below).
- `tables.err` names a grammar that cannot build: an undeclared symbol, or a reachable rule that
  derives no terminal string.
- `build_lalr(gb, root, policy)` takes bison's `lr.default-reduction` as `DefaultReduction`
  (`most`, the default; `consistent`; `accepting`): `tables.defred[state]` is the state's default
  reduction (-1 none), `tables.defaulted[state]` says it reduces without reading a token, and
  `set_default_reductions(tables, policy)` sets them again under another value.
- `lr_parse(tables, tokens)` runs one stack (the first action of a conflicting cell) and returns
  the reductions, or the position, state, refused terminal and the exact expected set; `reads`
  gives, per reduction, the tokens read when it ran.

Precedence and associativity go through `bison/prec`, over a built table, as yacc applies them:

```das
options gen2
require bison/lalr
require bison/prec

[export]
def main() {
    var gb : LalrBuilder
    let plus = term_id(gb, "+")
    let star = term_id(gb, "*")
    let num = term_id(gb, "num")
    let e = rule_id(gb, "E")
    add_production(gb, e, [rule_sym(e), term_sym(plus), rule_sym(e)])
    add_production(gb, e, [rule_sym(e), term_sym(star), rule_sym(e)])
    add_production(gb, e, [term_sym(num)])
    prec_left(gb, [plus])           // %left '+'
    prec_left(gb, [star])           // %left '*' - a later line binds tighter
    let tables <- build_lalr(gb, e) // 4 shift/reduce conflicts, all kept
    let res <- resolve_precedence(tables, gb)
    print("{res.report.by_precedence} resolved, {res.tables.conflicts} left\n")
    print(format_report(res.report)) // the unresolved cells, as bison -v lists them
    let r <- lr_parse(res.tables, [num, plus, num, star, num])
}
```

- `prec_left` / `prec_right` / `prec_nonassoc(gb, terms)`: each call is the next level up.
  `prec_of_production(gb, prod, term)` is `%prec term` for production `prod` (its index in
  `gb.prods`). A production otherwise takes its last terminal's level.
- `resolve_precedence(tables, gb)` returns `PrecResult`: `tables`, a resolved copy (the input is
  not changed), and `report`: `by_precedence`, `by_default`, `nonassoc_errors`, bison's
  `shift_reduce` / `reduce_reduce` counts, and one `PrecCell` per conflicting cell. A cell nothing
  declared for is resolved yacc's default way (shift, else the earliest production), stays in
  `conflicts` and `alt`, and is listed by `format_report`; a `%nonassoc` tie is an error cell.

Byte grammars - terminals as byte sets - go through `bison/bytes`: `GrammarBuilder`, `sym_byte`,
`sym_bytes`, `sym_rule`, `build_grammar(gb, root) : Grammar` with `byte_class`, `nclasses` and
the core's `tables`; `lr_parse_bytes(g, "text")` parses a string.

Install: `daspkg install github.com/lookibed/dasBison` (it brings dasFlex), then
`require bison/bison_macro`, `require bison/lalr` or `require bison/bytes`. Run the tests from a
daslang checkout:
`daslang -load_module <dasBison> -load_module <dasFlex> dastest/dastest.das -- --test <dasBison>/tests`. Design and the
rules a change must keep: `ARCHITECTURE.md`, `ARCHITECTURE_MACRO.md`, `REVIEW.md`.

The C11 example (`examples/c11`, and `tests/c11_showcase_tests.das` through it) requires dasFlex's C
lexer by a relative path, `../../../dasFlex/examples/c_lexer/c_lexer.das`: it assumes a dasFlex
checkout beside the dasBison one (`<dir>/dasBison`, `<dir>/dasFlex`).

## Stand

Speed figures of the C grammar, by kind: a full parse, the automaton alone and the table build are three tables, and no
figure of one belongs in another. `python3 stand/gen.py` writes them from `stand/cells.tsv` and the notes beside them from
`stand/notes.tsv`; `python3 stand/gen.py --check` fails when they differ, or when a filled cell lacks its commits, its command or its sealed record, or is not the
value the record holds. An empty cell says what is missing. `stand/records` holds the sha256 of each sealed file and a
generated summary with its own sha256, so a figure edited in a summary is refused anywhere; `--originals <dir>` or
`STAND_ORIGINALS` names the folder of the sealed records, and the check then compares both with them - only that
comparison shows a summary and its sha256 rewritten together. `python3 stand/pairs.py <record>` says whether a sealed run
counts - each arm that has a twin is in step with it - and reads the paired ratio of the table drive to the direct-coded drive
out of a run that has both with their twins. `python3 stand/fill_base.py <record> <record> <record>` fills the present base from
its three sealed records, one per table, and writes nothing when one of them does not count.

<!-- stand:begin (written by stand/gen.py from stand/cells.tsv and stand/notes.tsv) -->
The three tables that follow are the base `2026-12-30`: one session per table. The previous base, on older commits, has tables of its own after them.

Note: between the two bases the same code reads about 9 % slower on this machine, cause UNKNOWN (probe: the plan of record `parser-refs-86abb7f5` rerun unchanged on a quiet machine); ratios are read only inside one run. This is an indication, level E2: in record `stand-ab-t1-5413b6a8` the recursive-descent parser at the previous base's commits (c2das-re fce86e7d, dasBison 30d895e) reads 16.26 ns/token on doom, where record `parser-refs-86abb7f5` reads 14.94. Record `stand-ab-t1-5413b6a8` is not sealed for quoting: the machine is not quiet during its run, and its doom A/A twin reads 1.046 of its arm. No table cell holds a figure of it.

### Full parse with tree

Measures: nanoseconds per preprocessed token of one pass over a corpus (PureDOOM, Lua): the parser reads the preprocessed tokens and builds its tree. Every daslang parser runs under `-jit`.

Does not measure: an automaton without its actions, the building of tables, preprocessing. A row marked "other scope" does other work than the rest and is no like-for-like neighbour.

| | doom, ns/token | lua, ns/token | what ran | session | evidence |
|---|---|---|---|---|---|
| RD (hand-written recursive descent) | 16.91 | 20.95 | full parse with tree: the recursive-descent C parser, `-jit`; preprocessing before the clock | stand-base-t1-27aa6115 | E3 PROPERTY |
| LR-table (dasBison) | 97.24 | 104.1 | full parse with tree: the `[bison]` C grammar with its lexer adapter and actions, `-jit`; preprocessing before the clock | stand-base-t1-27aa6115 | E3 PROPERTY |
| LR-code (direct-coded) | not measured: a direct-coded driver of the C grammar with its actions - filled by item П5 | not measured: a direct-coded driver of the C grammar with its actions - filled by item П5 | - | - | - |
| GNU Bison with actions | 34.78 | 37.64 | other scope: reference row - Bison 3.8.2's C parser of our C grammar, clang -O2, over the recorded token kinds; its tree is one generic node per reduction (production number, pointers to its children) and one leaf per token (kind, index in the stream), one separate tree per recorded parse. It is NOT our parsers' AST: no node kinds or types, no source positions, no symbols, no semantic checks, and no lexer or typedef-name lookup runs (the recording already holds their answers) | stand-base-t1-27aa6115 | E3 PROPERTY |
| clang `-fsyntax-only` | 427.1 | 440.8 | other scope: lexing + parsing + semantic analysis, net of process start; one process per unit | stand-base-t1-27aa6115 | E3 PROPERTY |

Reference line for the speed goal, inside the sealed run `stand-base-t1-27aa6115`, each figure the median seconds of an arm over the median seconds of RD: GNU Bison's C parser of the same grammar, building a generic tree, reads 2.06 x RD on doom and 1.80 x RD on lua; our LR-table parser reads 5.75 x RD on doom and 4.97 x RD on lua. The Bison tree is NOT our parsers' tree: it has no node kinds or types, no positions and no symbols, and its parser runs no semantic checks, no lexer and no typedef lookup, so its ratio is no like-for-like bound for ours.

### Automaton only

Measures: nanoseconds per preprocessed token of one pass over a recorded stream of token kinds, with empty actions: shifts, reductions and gotos of the C grammar.

Does not measure: a parse - there is no lexer and no tree. The replay drive moves no values and no positions and takes another number of loop turns than the live parser, so its figure is neither an upper nor a lower bound of the live engine's cost.

| | doom, ns/token | lua, ns/token | what ran | session | evidence |
|---|---|---|---|---|---|
| LR-table (dasBison, replay drive) | 42.21 | 44.87 | automaton only: the generated table drive, empty actions, recorded kinds, `-jit` | stand-base-t2-b03e9339 | E3 PROPERTY |
| LR-code (direct-coded) | 19.00 | 22.02 | automaton only: the generated direct-coded drive of the same tables, empty actions, recorded kinds, `-jit` | stand-base-t2-b03e9339 | E3 PROPERTY |
| GNU Bison | 30.12 | 32.88 | automaton only: Bison's C parser, `lr.default-reduction=consistent`, empty actions, recorded kinds, clang -O2 | stand-base-t2-b03e9339 | E3 PROPERTY |
| GNU Bison, `most` | 27.17 | 29.46 | automaton only: the same with `lr.default-reduction=most` | stand-base-t2-b03e9339 | E3 PROPERTY |
| dasLR1 executor | 160.3 | 155.6 | automaton only: dasLR1's own acceptor over the resolved tables (dasBison's precedence and defaults applied, no conflict left to fork at), from the pinned core (fork commit 0273e7f7b5), recorded kinds, `-jit` | stand-base-t2-b03e9339 | E3 PROPERTY |

### Table build

Measures: one builder call on the C grammar (812 states), the table build only, one call per process: the milliseconds of the call (median of the runs), and the peak memory (MB of 10^6 bytes) of the whole process, the heavy scope peak of the arm's one prep run. Shown to one decimal; `stand/cells.tsv` holds the record's figure.

Does not measure: the speed of a parser over those tables, or the memory of the builder alone: the scope also holds daslang, the compiled program and the runner that starts it.

| | time, interpreter, ms | time, -jit, ms | peak memory, interpreter, MB | peak memory, -jit, MB | what ran | session | evidence |
|---|---|---|---|---|---|---|---|
| dasBison | 548.2 | 88.9 | 63.4 | 131.4 | table build: one call of dasBison's `build_lalr` on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-base-t3-2da21fed | E3 PROPERTY |
| dasLR1 | 6408.6 | 1186.2 | 466.9 | 531.6 | table build: one call of dasLR1's `build_grammar` on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-base-t3-2da21fed | E3 PROPERTY |
| dasLR1 + fork PR 121 | 551.3 | 72.3 | 66.8 | 134.5 | table build: one call of dasLR1's `build_grammar` with `lr1.das` of fork PR 121 on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-base-t3-2da21fed | E3 PROPERTY |
| dasLR1 pinned core (fork commit 0273e7f7b5, the copy dasBison carries) | 556.4 | 73.4 | 67.4 | 134.4 | table build: one call of `build_grammar` of the pinned core on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-base-t3-2da21fed | E3 PROPERTY |

### Previous base, older commits

The same three tables, measured earlier on older commits: each measures what its namesake above does. A figure here forms no ratio with one of the base `2026-12-30`, whose sessions are others.

#### Full parse with tree

| | doom, ns/token | lua, ns/token | what ran | session | evidence |
|---|---|---|---|---|---|
| RD (hand-written recursive descent) | 14.94 | 18.65 | full parse with tree: the recursive-descent C parser, `-jit`; preprocessing before the clock | parser-refs-86abb7f5 | E3 PROPERTY |
| LR-table (dasBison) | 85.95 | 90.59 | full parse with tree: the `[bison]` C grammar with its lexer adapter and actions, `-jit`; preprocessing before the clock | parser-refs-86abb7f5 | E3 PROPERTY |
| clang `-fsyntax-only` | 416.6 | 439.7 | other scope: lexing + parsing + semantic analysis, net of process start; one process per unit | parser-refs-86abb7f5 | E3 PROPERTY |

#### Automaton only

| | doom, ns/token | lua, ns/token | what ran | session | evidence |
|---|---|---|---|---|---|
| LR-table (dasBison, replay drive) | 40.59 | 43.31 | automaton only: the generated table drive, empty actions, recorded kinds, `-jit` | parser-refs-86abb7f5 | E3 PROPERTY |
| LR-code (direct-coded) | 18.81 | 21.14 | automaton only: the generated direct-coded drive of the same tables, empty actions, recorded kinds, `-jit` | stand-td-9cadaa18 | E3 PROPERTY |
| GNU Bison | 29.50 | 32.26 | automaton only: Bison's C parser, `lr.default-reduction=consistent`, empty actions, recorded kinds, clang -O2 | parser-refs-86abb7f5 | E3 PROPERTY |
| GNU Bison, `most` | 26.50 | 28.78 | automaton only: the same with `lr.default-reduction=most` | parser-refs-86abb7f5 | E3 PROPERTY |

#### Table build

| | time, interpreter, ms | time, -jit, ms | peak memory, interpreter, MB | peak memory, -jit, MB | what ran | session | evidence |
|---|---|---|---|---|---|---|---|
| dasBison | 549.4 | 88.1 | 63.1 | 130.9 | table build: one call of dasBison's `build_lalr` on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-t3-c7a0ed39 | E3 PROPERTY |
| dasLR1 | 6382.3 | 1131.9 | 466.9 | 534.8 | table build: one call of dasLR1's `build_grammar` on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-t3-c7a0ed39 | E3 PROPERTY |
| dasLR1 + fork PR 121 | 554.1 | 72.3 | 66.7 | 134.3 | table build: one call of dasLR1's `build_grammar` with `lr1.das` of fork PR 121 on the C grammar (812 states), table build only; table build: whole-process heavy scope peak from prep of one builder call on the C grammar (812 states), not builder-only | stand-t3-c7a0ed39 | E3 PROPERTY |

### Sessions

A session is one run of one plan on one quiet machine. Two figures are compared only inside one session and one table.

Base `2026-12-30`:

- `stand-base-t1-27aa6115`: record `stand-base-t1-27aa6115`, sha256 of its manifest `e55b5da4d721dd4ccbe6746cdbc4937196066c358016626cce6bb937d428f109`; what it holds is in `stand/records/stand-base-t1-27aa6115`.
  A/A control, median ratio of an arm to its own twin: doom `stand-bison-tree` 0.999, `stand-rd-jit` 1.000 (14 of 14 A/A ratios within 1.00 +- 0.05); doom-clang has no twin; lua `stand-bison-tree` 0.999, `stand-rd-jit` 1.011 (14 of 14 A/A ratios within 1.00 +- 0.05); lua-clang has no twin.
- `stand-base-t2-b03e9339`: record `stand-base-t2-b03e9339`, sha256 of its manifest `58ce798dac45f7e8690fd9521e134d2b51886debc489afe296fa5b9fa36767c8`; what it holds is in `stand/records/stand-base-t2-b03e9339`.
  A/A control, median ratio of an arm to its own twin: doom `stand-daslr1-exec` 0.991, `stand-lr-replay-jit` 1.005 (14 of 14 A/A ratios within 1.00 +- 0.05); lua `stand-daslr1-exec` 1.002, `stand-lr-replay-jit` 1.009 (14 of 14 A/A ratios within 1.00 +- 0.05).
- `stand-base-t3-2da21fed`: record `stand-base-t3-2da21fed`, sha256 of its manifest `d18d8905a17d38bf80beaf74bbe9d84a77666847f9c49a32fc8d99557ed391e1`; what it holds is in `stand/records/stand-base-t3-2da21fed`.
  A/A control, median ratio of an arm to its own twin: cgrammar `stand-daslr1-core-interp` 1.016, `stand-daslr1-core-jit` 1.000, `stand-daslr1-jit` 0.996, `stand-daslr1-pr121-jit` 0.997 (27 of 28 A/A ratios within 1.00 +- 0.05).

Previous base:

- `parser-refs-86abb7f5`: record `parser-refs-86abb7f5`, sha256 of its manifest `9bdac18478cfed63e25ceac858a047dbd1658288e73c7212dee73527d42bcf9e`; what it holds is in `stand/records/parser-refs-86abb7f5`.
- `stand-t3-c7a0ed39`: record `stand-t3-c7a0ed39`, sha256 of its manifest `72ccec1a26593fde1fb467e45915dd4e9a338c29aed19cd96685cd55524f4283`; what it holds is in `stand/records/stand-t3-c7a0ed39`.
- `stand-td-9cadaa18`: record `stand-td-9cadaa18`, sha256 of its manifest `21292ee6de3e78dc939903ddb1749fb8fc51d520beec6e8e5c5e9dbd3049b2aa`; what it holds is in `stand/records/stand-td-9cadaa18`.
  Automaton only, seconds of the table drive over seconds of the direct-coded drive, median of the paired ratios: doom 2.24 (interquartile range 2.20..2.26, 0 outliers); lua 2.09 (interquartile range 2.09..2.10, 2 outliers).

Each cell's commits, command, record and evidence level are its row of `stand/cells.tsv`.
<!-- stand:end -->

## The C11 example

`examples/c11/c11_parser.das` is the C11 grammar of Degener/Lee through `[bison]`, every yacc
production one rule with its yacc right-hand side, over dasFlex's C lexer. It checks syntax; its
other job is the kind of every word, which the actions and the scan keep together under bison's
default `most`. Two conflicts are left: the dangling else shifts by default (`expected = 1`), and
`_Atomic (` is the type specifier `_Atomic ( type-name )` (C11 6.7.2.4), two precedence lines
putting `'('` above ATOMIC. `c11_tokens` drops GNU `__attribute__`, `__asm__` and `__typeof__`
with their parenthesized arguments and `__extension__`, `__inline`, `__restrict`, and joins
adjacent string literals.

**Typedef names.** `storage_class_specifier` yields whether it is TYPEDEF; the innermost
`declaration_specifiers` reduction (the list's last specifier, right recursion) pushes that flag on
`p.specifiers`, each enclosing one widens it, and the consumers of a list (`declaration`,
`function_definition`, `parameter_declaration`) pop it. `init_declarator` - reduced on the `,` or
`;` after it, before the next token is read - makes its name a TYPEDEF_NAME in the lexer's
symbol table under TYPEDEF, an IDENTIFIER otherwise.

**Scopes.** `C11Lexer` keeps an undo log of the symbol kinds a scope changed; closing a scope puts
them back. The scopes of ordinary names are clang's (C11 6.2.1): a compound statement, a selection
or iteration statement and each of its substatements, braced or not (C11 6.8.4p3, 6.8.5p5), and a
parameter list. A struct body, an initializer's braces and a compound literal are none - an
enumerator declared in one belongs to the scope around it. The scan opens a scope as it reads the
token: a `{` where a statement starts or after a function declarator's `)` (not after `=`, `struct`,
`union` or `enum`, nor after a cast's `)`), the `(` after `if`, `switch`, `while` or `for`, the
first token of a substatement (after a condition's `)`, `else` or `do`), and the `(` of a parameter
list of a declarator - right after a declarator's name or after a `)` - before any of its names, so
an enumerator of a parameter's type is the list's. The production's action closes a statement's
scope and its last substatement's; `else` closes the substatement before it as it is read, and so
does a do's `while` - read after a `;` or `}` at the `do`'s nesting depth - so the words after them
are read in the scope around; a list's closes once the token after its `)` is asked for, so the
reduce of the function declarator still sees the names. Each scope carries what opened it and closes
by that tag: an `if` without `else` reads the token past its statement to rule out ELSE, and when
that token is a `{`, the block's scope is already open when the `if`'s action closes the `if`'s
scope - the block stays open as the `if`'s sibling, and what the `if`'s scope changed goes back
under it. The body's scope holds the parameters and enumerators of the declarator's own list - the
first list after the function's name (C11 6.7.6.3), the name possibly in parentheses - and no other:
the declarator's reduce on that list carries its names out through the enclosing parentheses; a
list's `)` drops the names of the lists inside it (a parameter's own function-pointer list), and the
lists after the own one (a returned function type's) carry nothing. Outside the parentheses the
names wait for the `{` right after the list's `)`, which declares them; any declaration drops them.
A K&R body declares nothing: an identifier list's names are identifiers already. An identifier list
is only a definition's own list; its declaration list follows only it and declares each of its names
once, with no initializer and no storage class but `register`. The actions refuse the rest through
`bison_refuse` in clang's words at clang's place - a missing `;` at the end of the token before it,
which the lexer records (`prev_end`); a struct member's identifier list too.
`c11_reclassify`, the `reclassify` hook, re-decides the token held across a scope-changing action.

**Declarator names.** A word whose symbol is a TYPEDEF_NAME reaches the parser as an IDENTIFIER
where a name is declared: after a type specifier of the same nesting level and before the level's
`=` (each `(` and `{` is a level; `;`, a `,` inside parentheses, the end of a compound statement and
the end of an identifier list end the names of a level, a `,` ends an initializer), in an enumerator
list, after `struct`, `union`, `enum`, `.`, `->` and `goto`, and as a label - followed by `:` where
a statement starts, which the scan reads one token ahead to know. A declarator's grouping
parenthesis - a `(` before the level's declarator name - reads names as its level does, `int
(*T)(void)` declaring T; in a parameter's declarator only where the parentheses open a pointer (the
first token past them is `*`), so `(int (*T))` names the parameter T and `(int (T))` stays a
function type taking T (C11 6.7.6.3p11); a `(` after the name, as an array bound's `(T)1`, is no
group; a cast's, `sizeof`'s and `_Atomic`'s parenthesis opens a level of its own, and
`_Atomic(...)`'s action marks the level outside its `)`. A declared name is in scope from the end of
its declarator (C11 6.2.1p7): the declarator's reduce, run with the `=` held, declares an
initialized name before the initializer is read, so in `T T = sizeof(T);` the last T is the object.
An enumerator is in scope from the end of its definition, its value included: the `enumerator`
reduce, run with the `,` or `}` held, declares it, so in `enum { T = sizeof(T) }` the second T is
the typedef. A type specifier's action marks its level; the `;` and `)` effects wait until the token
after them is asked for, so the actions that token's reduces run see the level they belong to. The
scan and the hook answer through one function, `c11_word_kind`.

`tests/c11_typedef_scope_tests.das` holds the 19 typedef-scope cases, the own-list cases, and the
scope, substatement, declarator-name, parameter-declarator, enumerator and label cases, with clang's
reading of every word, and the inputs clang refuses or that close what was never opened, refused as
syntax errors.
