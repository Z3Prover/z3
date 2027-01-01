(declare-fun P (Int) Bool) (declare-fun Q (Int) Bool)
(assert (not (exists ((x Int)) (or (P x) (Q x)))))
(assert (Q 3))
(check-sat)
