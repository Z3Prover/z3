(declare-fun R (Int Int) Bool)
(assert (forall ((x Int)) (exists ((y Int)) (not (not (R x y))))))
(assert (forall ((y Int)) (not (R 0 y))))
(check-sat)
