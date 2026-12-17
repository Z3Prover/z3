; log nla: 7 is not a product of two integers between 1 and 7
(declare-const x Int)
(declare-const y Int)
(assert (= (* x y) 7))
(assert (> x 1))
(assert (> y 1))
(assert (< x 7))
(assert (< y 7))
(check-sat)
