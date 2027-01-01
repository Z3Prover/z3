(declare-fun f (Bool) Int)
(assert (forall ((b Bool)) (>= (f b) 0)))
(assert (< (f false) 0))
(check-sat)
