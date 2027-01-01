(declare-fun p (Bool) Bool)
(assert (not (exists ((b Bool)) (and (not b) (p b)))))
(assert (p false))
(check-sat)
