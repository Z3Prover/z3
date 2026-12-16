; expected: unsat unsat
(declare-const x Int)
(assert (= (+ x x) 1))
(echo "legacy")
(check-sat-using (then elim-uncnstr2 smt))
(echo "arena")
(check-sat-using (then elim-unconstrained-arena smt))
