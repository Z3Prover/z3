(declare-fun P (Int) Bool)
(assert (not (forall ((x Int)) (P x))))
(assert (forall ((x Int)) (P x)))
(check-sat)
