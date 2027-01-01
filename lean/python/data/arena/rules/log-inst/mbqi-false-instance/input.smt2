(declare-const a Int)
(assert (forall ((x Int)) (< x a)))
(check-sat)
