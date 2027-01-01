(declare-fun P (Int) Bool)
(assert (not (exists ((x Int) (unused Bool)) (P x))))
(assert (P 0))
(check-sat)
