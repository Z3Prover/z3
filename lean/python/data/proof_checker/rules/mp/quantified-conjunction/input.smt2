(declare-fun f (Int) Bool)
(assert (forall ((x Int)) (and (f x) true)))
(assert (not (f 0)))
(check-sat)
