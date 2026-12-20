(declare-fun P (Int) Bool)
(assert (exists ((x Int)) (and (P x) (P 0))))
(assert (not (P 0)))
(check-sat)
