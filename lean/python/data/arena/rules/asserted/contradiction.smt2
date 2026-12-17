; asserted: an assertion of the input
(declare-const p Bool)
(assert (and p (not p)))
(check-sat)
