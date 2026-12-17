; log inst: the instance P(3) of a universal formula
(declare-fun P (Int) Bool)
(assert (forall ((z Int)) (P z)))
(assert (not (P 3)))
(check-sat)
