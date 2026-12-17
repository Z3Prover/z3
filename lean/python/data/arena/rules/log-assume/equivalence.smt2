; log assume: an input clause, implied by an assertion
(declare-const p Bool)
(declare-const x Int)
(assert (= p (> x 0)))
(assert p)
(assert (< x 0))
(check-sat)
