; asserted: an assertion of the input
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (xor p q))
(assert (xor q r))
(assert (xor p r))
(check-sat)
