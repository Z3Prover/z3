(declare-fun f (Int) Int)
(assert (forall ((x Int)) (> (f x) 0)))
(assert (forall ((x Int)) (<= (f x) 0)))
(check-sat)
