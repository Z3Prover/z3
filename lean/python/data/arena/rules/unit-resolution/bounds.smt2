; unit-resolution: resolves a clause with unit literals
(declare-const x Int)
(assert (>= x 1))
(assert (<= x 0))
(check-sat)
