; log farkas: a linear arithmetic lemma with Farkas coefficients
(declare-const p Bool)
(declare-const x Int)
(assert (= p (> x 0)))
(assert p)
(assert (< x 0))
(check-sat)
