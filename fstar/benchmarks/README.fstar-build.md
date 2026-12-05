# F* build obligations

`fstar-build/` contains the provided snapshot of 583 SMT-LIB query logs, including
Pulse obligations under `fstar-build/pulse/`. The import preserved every file's
bytes and checked every SHA-256 against the local source snapshot, commit
`4a1c6554fad918f1848c302b2a1c2ce2c37003d4`.

These are incremental solver query streams, not independent single-query tests.
Preserve their push/pop/reset/check-sat sequencing when collecting or replaying
UNSAT proof obligations. Use the native checker's interactive mode and compare
the same checks before and after a repair. Bound input counts and execution time;
some logs are large. No external benchmark repository is needed to access them.
