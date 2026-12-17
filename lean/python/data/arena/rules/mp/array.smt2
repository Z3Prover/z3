; mp: from p and p = q (or p => q), q
(declare-const x Int)
(declare-const A (Array Int Int))
(assert (= (select (store A x 3) x) 4))
(check-sat)
