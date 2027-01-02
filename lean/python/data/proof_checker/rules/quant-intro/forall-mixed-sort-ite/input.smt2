(declare-fun R (Int Int) Bool)
(assert (forall ((x Int) (b Bool)) (R x (ite b x x))))
(assert (not (R 7 7)))
(check-sat)
