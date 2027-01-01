(declare-sort U 0)
(declare-const a U)
(assert (forall ((x U)) (not (= x a))))
(check-sat)
