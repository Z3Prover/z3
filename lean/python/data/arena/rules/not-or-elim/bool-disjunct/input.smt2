(declare-const p Bool) (declare-const q Bool)
(assert (not (or p q)))
(assert p)
(check-sat)
