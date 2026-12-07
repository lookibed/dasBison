# dasBison follow-up ledger

Every row is planned work: what is missing, what it costs now, and when it is done.

| item | what is missing and its effect now | needed by | done with |
|---|---|---|---|
| expected-set cap | The default message lists the whole expected set (up to 70 names in the C11 grammar); bison names at most four and otherwise only the unexpected token. Capping it changes the default text every error test pins. | readable default errors for large grammars | a cap in `bison_default_text`, the pinned error texts updated, the cap's rule in `ARCHITECTURE_ERRORS.md#macro-errors` |
| C11 abstract identifier list | `int f(a) int (*a)(int (*)(x)); {}` is a syntax error with the whole expected set; clang says `a parameter list without types is only allowed in a function definition` at 1:27. The example's grammar has no identifier list in an abstract declarator, and the grammar is pinned to the tests' C11 grammar. | the example refusing every K&R shape in clang's words | an abstract-declarator production in both grammars that refuses through `bison_refuse` at the list's first name, a row in `test_knr_refusals` |
| C11 dropped `__extension__` | `int f(a) __extension__ int a; { return a; }` is accepted: the lexer drops `__extension__`, so the declaration list never sees it; clang says `expected function body after function declarator` at 1:10. | the example refusing every K&R shape in clang's words | the lexer keeping the dropped keyword's position for the declaration-list check, a row in `test_knr_refusals` |
