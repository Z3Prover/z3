(declare-const x Int)
(assert (= (+ x 1) 2))
(assert (not (= x 1)))
(check-sat)
