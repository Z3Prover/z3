; mp: from p and p = q (or p => q), q
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (exists ((x Int)) (and (P x) (> x 2))))
(assert (forall ((x Int)) (=> (> x 0) (not (P x)))))
(check-sat)
