; log assume: an input clause, implied by an assertion
(declare-const p Bool)
(declare-const x Int)
(assert (ite p (> x 2) (> x 3)))
(assert (< x 1))
(check-sat)
