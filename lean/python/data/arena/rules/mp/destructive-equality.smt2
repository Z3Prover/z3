; mp: from p and p = q (or p => q), q
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (or (not (= x 3)) (P x))))
(assert (not (P 3)))
(check-sat)
