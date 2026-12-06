# dasBison follow-up ledger

Every row is planned work: what is missing, what it costs now, and when it is done.

| item | what is missing and its effect now | needed by | done with |
|---|---|---|---|
| K&R declaration list names a parameter its identifier list lacks | The C11 example accepts `int f(a) int b; { return 0; }`, which clang refuses (`parameter named 'b' is missing`, at `b`): the example keeps no record of which names a declaration list declares. | a production C parser that gives clang's diagnostics | the declaration list's declarators checked against the identifier list's names, refused through `bison_refuse` at the name |
