(declare-const x Int)
(assert (>= (div x 2) 2))
(assert (<= x 3))
(check-sat)
