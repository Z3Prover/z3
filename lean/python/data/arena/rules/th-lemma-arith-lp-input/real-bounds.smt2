; th-lemma arith lp-input: an input bound of the LP solver's explanation
(declare-const a Real)
(declare-const b Real)
(assert (<= (+ a b) 1.0))
(assert (>= a 1.0))
(assert (> b 0.5))
(check-sat)
