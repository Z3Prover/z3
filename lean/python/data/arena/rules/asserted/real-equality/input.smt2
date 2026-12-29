(declare-const x Real) (declare-const y Real)
(assert (= x y))
(assert (not (= x y)))
(check-sat)
