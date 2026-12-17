; log assume: an input clause, implied by an assertion
(declare-const a Real)
(declare-const b Real)
(assert (<= (+ a b) 1.0))
(assert (>= a 1.0))
(assert (> b 0.5))
(check-sat)
