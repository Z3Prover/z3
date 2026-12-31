(declare-const p Bool)
(assert (forall ((x Int) (y Int)) (or (not (= x y)) p)))
(assert (not p))
(check-sat)
