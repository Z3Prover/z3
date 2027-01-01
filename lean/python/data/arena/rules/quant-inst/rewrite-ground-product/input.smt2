(declare-fun f (Int) Int)
(assert (forall ((x Int)) (! (>= (* x (f x)) 1) :pattern ((f x)))))
(assert (= (f 0) 7))
(check-sat)
