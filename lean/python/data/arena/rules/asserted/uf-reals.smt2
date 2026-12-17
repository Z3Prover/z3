; asserted: an assertion of the input
(declare-const a Real)
(declare-const b Real)
(declare-fun h (Real) Real)
(assert (= a b))
(assert (> (h a) (h b)))
(check-sat)
