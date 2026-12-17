; log assume: an input clause, implied by an assertion
(declare-const a Real)
(declare-const b Real)
(declare-fun h (Real) Real)
(assert (= a b))
(assert (> (h a) (h b)))
(check-sat)
