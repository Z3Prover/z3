(declare-fun p (Bool) Bool)
(assert (forall ((b Bool)) (or (not b) (p b))))
(assert (not (p true)))
(check-sat)
