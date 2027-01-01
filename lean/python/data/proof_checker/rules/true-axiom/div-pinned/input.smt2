(declare-const x Int)
(assert (= (div x 2) 1))
(assert (= x 0))
(check-sat)
