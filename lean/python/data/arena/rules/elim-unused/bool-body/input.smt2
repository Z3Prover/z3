(declare-const p Bool)
(assert (forall ((x Int)) p))
(assert (not p))
(check-sat)
