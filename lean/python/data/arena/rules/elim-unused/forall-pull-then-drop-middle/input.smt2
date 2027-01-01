(declare-fun R (Int Real) Bool)
(assert (forall ((x Int) (unused Bool)) (forall ((y Real)) (R x y))))
(assert (not (R 0 0.0)))
(check-sat)
