(declare-fun P (Int) Bool)
(assert (exists ((x Int)) (not (not (P x)))))
(assert (forall ((x Int)) (not (P x))))
(check-sat)
