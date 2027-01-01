(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (P (+ 1 1 x))))
(assert (not (P 3)))
(check-sat)
