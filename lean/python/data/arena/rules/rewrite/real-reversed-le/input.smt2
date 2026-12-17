(declare-const x Real)
(assert (<= 1.0 x))
(assert (<= x 0.0))
(check-sat)
