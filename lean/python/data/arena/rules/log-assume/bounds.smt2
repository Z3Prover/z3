; log assume: an input clause, implied by an assertion
(declare-const x Int)
(assert (>= x 1))
(assert (<= x 0))
(check-sat)
