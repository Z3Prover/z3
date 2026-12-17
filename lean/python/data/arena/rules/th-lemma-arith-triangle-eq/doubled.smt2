; th-lemma arith triangle-eq: x = y from x <= y and x >= y
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ y y)))
(assert (not (= x y)))
(check-sat)
