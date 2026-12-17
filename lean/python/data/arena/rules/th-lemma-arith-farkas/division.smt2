; th-lemma arith farkas: linear arithmetic conflict with Farkas coefficients
(declare-const x Int)
(assert (= (div x 2) 3))
(assert (< x 5))
(check-sat)
