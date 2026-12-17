; monotonicity: congruence: equal arguments give equal applications
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (<= (- x y) -1))
(assert (<= (- y z) -1))
(assert (<= (- z x) -1))
(check-sat)
