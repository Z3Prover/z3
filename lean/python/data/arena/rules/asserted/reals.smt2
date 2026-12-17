; asserted: an assertion of the input
(declare-const a Real)
(declare-const b Real)
(assert (> a b))
(assert (> b a))
(check-sat)
