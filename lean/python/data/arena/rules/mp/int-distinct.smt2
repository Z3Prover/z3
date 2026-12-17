; mp: from p and p = q (or p => q), q
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (distinct x y z))
(assert (<= 0 x 1))
(assert (<= 0 y 1))
(assert (<= 0 z 1))
(check-sat)
