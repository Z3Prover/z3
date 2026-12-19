(declare-fun P (Int) Bool)
(assert (and (forall ((x Int)) (P x)) (not (P 3))))
(check-sat)
