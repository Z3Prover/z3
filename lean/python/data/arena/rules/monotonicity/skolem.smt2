; monotonicity: congruence: equal arguments give equal applications
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (not (forall ((x Int)) (exists ((y Int)) (and (> (f x) y) (=> (> (f y) 2) (> (f x) 1)))))))
(assert (forall ((x Int)) (> (f x) 5)))
(check-sat)
