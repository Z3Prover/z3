(declare-fun P (Int) Bool)
(assert (forall ((x Int) (y Int)) (or (not (= x y)) (P x))))
(assert (not (P 0)))
(check-sat)
