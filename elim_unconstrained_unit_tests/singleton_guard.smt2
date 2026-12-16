; expected: unsat unsat
(declare-datatype One ((only)))
(declare-const x One)
(assert (not (= x only)))
(echo "legacy")
(check-sat-using (then elim-uncnstr2 smt))
(echo "arena")
(check-sat-using (then elim-unconstrained-arena smt))
