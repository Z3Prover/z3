(declare-const p Bool) (declare-const q Bool)
(assert (= p true))
(assert (not p))
(check-sat)
