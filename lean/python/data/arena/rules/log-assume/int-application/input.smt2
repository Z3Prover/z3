(declare-fun f (Int) Int) (declare-const x Int)
(assert (> (f x) 0))
(assert (< (f x) 1))
(check-sat)
