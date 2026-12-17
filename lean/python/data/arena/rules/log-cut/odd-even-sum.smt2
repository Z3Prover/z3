; log cut: 2x + 4y is even, so it is not 3
(declare-const x Int)
(declare-const y Int)
(assert (>= (+ (* 2 x) (* 4 y)) 3))
(assert (<= (+ (* 2 x) (* 4 y)) 3))
(check-sat)
