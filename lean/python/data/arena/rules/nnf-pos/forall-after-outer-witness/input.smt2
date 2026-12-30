(declare-fun P (Int Int) Bool)
(assert (exists ((x Int)) (forall ((y Int)) (P x y))))
(assert (forall ((x Int)) (not (P x 0))))
(check-sat)
