; monotonicity: congruence: equal arguments give equal applications
(declare-const x Int)
(declare-const A (Array Int Int))
(assert (= A (store A x 1)))
(assert (not (= (select A x) 1)))
(check-sat)
