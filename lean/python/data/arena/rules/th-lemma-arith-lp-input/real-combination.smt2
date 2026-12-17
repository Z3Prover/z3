; th-lemma arith lp-input: an input bound of the LP solver's explanation
(declare-const a Real)
(declare-const b Real)
(assert (<= (+ (* 2.0 a) b) 1.0))
(assert (>= b (* 3.0 a)))
(assert (> a 1.0))
(check-sat)
