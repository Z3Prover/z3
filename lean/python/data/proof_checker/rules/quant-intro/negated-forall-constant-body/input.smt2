(declare-fun P (Int) Bool)
(assert (not (forall ((x Int)) (=> (P x) true))))
(check-sat)
