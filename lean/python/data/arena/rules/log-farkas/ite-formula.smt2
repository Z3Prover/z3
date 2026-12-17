; log farkas: a linear arithmetic lemma with Farkas coefficients
(declare-const p Bool)
(declare-const x Int)
(assert (ite p (> x 2) (> x 3)))
(assert (< x 1))
(check-sat)
