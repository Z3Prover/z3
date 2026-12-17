; th-lemma arith farkas: linear arithmetic conflict with Farkas coefficients
(declare-const a Real)
(declare-const b Real)
(assert (> a b))
(assert (> b a))
(check-sat)
