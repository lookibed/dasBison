# dasBison architecture: the `%bison~` reader

A companion of `ARCHITECTURE.md`, under the same contract (`ARCHITECTURE_COMMON.md`): the `%bison~`
reader, the text front end of the `[bison]` macro `ARCHITECTURE_MACRO.md` describes.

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
rule's type is inferred by `[bison]` from its first action (`ARCHITECTURE_MACRO.md#values`).
`$$ = value` becomes `return value`, so it ends the action; a value that has to move is returned
with `return <- $n`.
`$n` on a quoted character or a rule that yields nothing, past the right-hand side, or on a rule
whose type the text does not declare is the reader's error.

The source keeps one output line per input line. An alternative's call goes on the line its action
starts on (its last symbol's when it has none), a multi-line action keeps its lines, calls that
share a line are separated by `;`, and the closing `}` takes the `%%` line. The parser is told the
source starts at the reader's line in the user's file, so `[bison]`'s errors at a rule, daslang's
errors inside an action and the reader's own errors - placed at the reader's line plus the line in
the text - all land on the line the user wrote.
