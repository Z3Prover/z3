(declare-fun P (Int Int) Bool)
(assert (forall ((x Int)) (or (P x x) (exists ((y Int)) (P y x)))))
(assert (forall ((z Int)) (not (P z 2))))
(check-sat)
