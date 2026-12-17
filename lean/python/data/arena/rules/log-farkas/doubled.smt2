; log farkas: a linear arithmetic lemma with Farkas coefficients
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ y y)))
(assert (not (= x y)))
(check-sat)
