(declare-fun P (Int) Bool)
(assert (exists ((x Int)) (and (P (+ x 0)) (not (P x)))))
(check-sat)
