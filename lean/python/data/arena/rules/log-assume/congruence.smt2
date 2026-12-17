; log assume: an input clause, implied by an assertion
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (= x y))
(assert (not (= (f x) (f y))))
(check-sat)
