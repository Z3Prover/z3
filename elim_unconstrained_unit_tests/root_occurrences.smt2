; expected: unsat unsat
(declare-const p Bool)
(assert p)
(assert (not p))
(echo "legacy")
(check-sat-using (then elim-uncnstr2 smt))
(echo "arena")
(check-sat-using (then elim-unconstrained-arena smt))
