; monotonicity: congruence: equal arguments give equal applications
(declare-const p Bool)
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (or p (forall ((x Int)) (P x))))
(assert (not p))
(assert (not (P 2)))
(check-sat)
