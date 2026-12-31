(declare-fun P (Int Int) Bool)
(assert (forall ((x Int)) (or (> x 0) (forall ((y Int)) (P x y)))))
(assert (not (P 0 1)))
(check-sat)
