(declare-fun R (Int Int) Bool)
(assert (not (forall ((x Int)) (exists ((y Int)) (R x y)))))
(assert (forall ((x Int)) (R x 0)))
(check-sat)
