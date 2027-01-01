(declare-fun P (Int) Bool)
(assert (forall ((unused Bool) (x Int)) (P x)))
(assert (not (P 0)))
(check-sat)
