# dasBison follow-up ledger

Every row is planned work: what is missing, what it costs now, and when it is done.

| item | what is missing and its effect now | needed by | done with |
|---|---|---|---|
| action-raised syntax error (bison's `YYERROR`) | An action cannot refuse the parse: after an action the driver checks nothing. The C11 example therefore accepts `typedef int T; int (*k(T))(int U) int T; { return 0; }` - a declaration list after a parameter-type list, which clang refuses. | a production C parser that gives clang's diagnostics | the error hook: an action sets a flag, the driver checks it after the action, emitted only when a grammar asks for it |
