; asserted: an assertion of the input
(declare-const x Int)
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (> (f x) x)))
(assert (< (f 3) 2))
(check-sat)
