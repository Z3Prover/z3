(declare-fun P (Int Int) Bool)
(assert (not (exists ((x Int)) (forall ((y Int)) (P x y)))))
(assert (forall ((y Int)) (P 0 y)))
(check-sat)
