(declare-fun p (Bool) Bool)
(assert (not (exists ((b Bool)) (and b (p b)))))
(assert (p true))
(check-sat)
