; expected: unsat unsat
(declare-const x Int)
(assert (forall ((i Int)) (not (= (+ x 1) i))))
(echo "legacy")
(check-sat-using (then elim-uncnstr2 smt))
(echo "arena")
(check-sat-using (then elim-unconstrained-arena smt))
