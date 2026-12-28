(declare-const x Int) (declare-fun f (Int) Bool)
(assert (f (+ x 1 2)))
(assert (not (f (+ 3 x))))
(check-sat)
