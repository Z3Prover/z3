(declare-fun P (Int Int) Bool)
(assert (forall ((x Int)) (exists ((y Int)) (P x y))))
(assert (forall ((y Int)) (not (P 0 y))))
(check-sat)
