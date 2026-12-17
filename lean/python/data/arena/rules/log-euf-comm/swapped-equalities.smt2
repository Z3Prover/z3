; log euf comm: equalities over an uninterpreted sort with swapped sides
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (= a b))
(assert (not (= (= c a) (= b c))))
(check-sat)
