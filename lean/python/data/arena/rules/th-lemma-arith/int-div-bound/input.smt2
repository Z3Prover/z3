(declare-const x Int)
(assert (>= (div x 2) 1))
(assert (<= x 1))
(check-sat)
