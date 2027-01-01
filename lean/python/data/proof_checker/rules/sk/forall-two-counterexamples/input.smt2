(declare-fun P (Int Int) Bool)
(assert (not (forall ((x Int) (y Int)) (P x y))))
(assert (forall ((x Int) (y Int)) (P x y)))
(check-sat)
