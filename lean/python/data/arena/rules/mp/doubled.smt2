; mp: from p and p = q (or p => q), q
(declare-const x Int)
(declare-const y Int)
(assert (= (* 2 x) (+ y y)))
(assert (not (= x y)))
(check-sat)
