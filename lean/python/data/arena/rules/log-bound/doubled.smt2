; log bound: a bound implied by other bounds
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ y y)))
(assert (not (= x y)))
(check-sat)
