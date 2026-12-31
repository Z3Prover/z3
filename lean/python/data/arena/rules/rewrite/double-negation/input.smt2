(declare-const p Bool)
(assert (not (not p)))
(assert (not p))
(check-sat)
