(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (P x y)))
(assert (not (P 0 1)))
(check-sat)
