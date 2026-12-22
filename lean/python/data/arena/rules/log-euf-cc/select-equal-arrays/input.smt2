(declare-const A (Array Int Int)) (declare-const B (Array Int Int)) (declare-const x Int)
(assert (= A B))
(assert (not (= (select A x) (select B x))))
(check-sat)
