(declare-const x Int) (declare-const y Int)
(assert (distinct x y))
(assert (= x y))
(check-sat)
