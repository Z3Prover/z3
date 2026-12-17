; asserted: an assertion of the input
(declare-const p Bool)
(declare-const q Bool)
(assert (not (and p q)))
(assert p)
(assert q)
(check-sat)
