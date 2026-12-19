(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (P x)))
(assert (not (P 0)))
(check-sat)
