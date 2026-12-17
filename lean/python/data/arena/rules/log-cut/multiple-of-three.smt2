; log cut: 3x - 3y lies strictly between two multiples of 3
(declare-const x Int)
(declare-const y Int)
(assert (<= 1 (- (* 3 x) (* 3 y))))
(assert (<= (- (* 3 x) (* 3 y)) 2))
(check-sat)
