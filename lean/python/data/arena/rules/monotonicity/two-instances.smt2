; monotonicity: congruence: equal arguments give equal applications
(declare-const x Int)
(declare-const y Int)
(declare-fun P (Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (P x) (P (+ x y)))))
(assert (P 0))
(assert (not (P 5)))
(check-sat)
