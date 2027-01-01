(declare-const p Bool)
(assert (forall ((x Int) (y Int)) p))
(assert (not p))
(check-sat)
