; log euf comm: (= x y) and (= y x) are congruent only up to commutativity
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Bool) Int)
(assert (not (= (f (= x y)) (f (= y x)))))
(check-sat)
