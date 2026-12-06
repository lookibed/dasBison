# dasBison follow-up ledger

Every row is planned work: what is missing, what it costs now, and when it is done.

| item | what is missing and its effect now | needed by | done with |
|---|---|---|---|
| expected-set cap | The default message lists the whole expected set (up to 70 names in the C11 grammar); bison names at most four and otherwise only the unexpected token. Capping it changes the default text every error test pins. | readable default errors for large grammars | a cap in `bison_default_text`, the pinned error texts updated, the cap's rule in `ARCHITECTURE_ERRORS.md#macro-errors` |
