(declare-const x Int)
(assert (>= 0 x))
(assert (>= x 1))
(check-sat)
