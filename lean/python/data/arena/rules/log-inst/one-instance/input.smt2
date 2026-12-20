(declare-fun P (Int) Bool)
(assert (forall ((z Int)) (P z)))
(assert (not (P 3)))
(check-sat)
