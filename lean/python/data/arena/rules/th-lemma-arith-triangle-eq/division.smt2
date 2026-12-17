; th-lemma arith triangle-eq: x = y from x <= y and x >= y
(declare-const x Int)
(assert (= (div x 2) 3))
(assert (< x 5))
(check-sat)
