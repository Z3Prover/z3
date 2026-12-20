(declare-fun f (Real) Real) (declare-const x Real)
(assert (> (f x) 0.0))
(assert (< (f x) 0.0))
(check-sat)
