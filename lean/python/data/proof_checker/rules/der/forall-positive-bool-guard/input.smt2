(declare-fun p (Bool) Bool)
(assert (forall ((b Bool)) (or b (p b))))
(assert (not (p false)))
(check-sat)
