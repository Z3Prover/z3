(declare-const x Int) (declare-fun f (Int) Bool)
(assert (f (- x)))
(assert (not (f (* (- 1) x))))
(check-sat)
