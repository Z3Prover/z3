; th-lemma arith triangle-eq: x = y from x <= y and x >= y
(declare-const a Real)
(declare-const b Real)
(declare-fun h (Real) Real)
(assert (= a b))
(assert (> (h a) (h b)))
(check-sat)
