(declare-const p Bool)
(assert (not (= (not (not p)) p)))
(check-sat)
