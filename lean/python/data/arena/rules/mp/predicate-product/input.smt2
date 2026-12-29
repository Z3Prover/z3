(declare-const x Int) (declare-fun f (Int) Bool)
(assert (f (* 2 3 x)))
(assert (not (f (* 6 x))))
(check-sat)
