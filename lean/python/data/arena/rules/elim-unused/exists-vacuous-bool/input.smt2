(declare-const p Bool)
(assert (exists ((unused Bool)) p))
(assert (not p))
(check-sat)
