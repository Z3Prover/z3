; th-lemma arith farkas: linear arithmetic conflict with Farkas coefficients
(declare-const a Real)
(assert (or (< a 0.0) (> a 10.0)))
(assert (>= a 1.0))
(assert (<= a 2.0))
(check-sat)
