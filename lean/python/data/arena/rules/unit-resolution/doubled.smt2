; unit-resolution: resolves a clause with unit literals
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ y y)))
(assert (not (= x y)))
(check-sat)
