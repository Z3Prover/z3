(declare-const x Real)
(assert (>= 0.0 x))
(assert (>= x 1.0))
(check-sat)
