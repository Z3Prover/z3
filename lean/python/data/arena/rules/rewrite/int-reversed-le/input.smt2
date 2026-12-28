(declare-const x Int)
(assert (<= 1 x))
(assert (<= x 0))
(check-sat)
