; unit-resolution: resolves a clause with unit literals
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (= x y))
(assert (not (= (f x) (f y))))
(check-sat)
