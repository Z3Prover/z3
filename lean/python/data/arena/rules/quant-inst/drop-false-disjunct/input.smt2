(declare-fun f (Int) Int)
(assert (forall ((x Int)) (! (or (= (f x) 8) (> x 0)) :pattern ((f x)))))
(assert (distinct (f (- 2)) 8))
(check-sat)
