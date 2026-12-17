; th-lemma arith triangle-eq: x = y from x <= y and x >= y
(declare-const p Bool)
(declare-const a Real)
(declare-const b Real)
(assert (> (ite p a b) 2.0))
(assert (< a 1.0))
(assert (< b 1.0))
(check-sat)
