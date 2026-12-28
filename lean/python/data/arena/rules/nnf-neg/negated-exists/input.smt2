(declare-fun P (Int) Bool)
(assert (not (exists ((x Int)) (P x))))
(assert (P 0))
(check-sat)
