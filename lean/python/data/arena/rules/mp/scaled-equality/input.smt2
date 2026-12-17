(declare-const x Int) (declare-const y Int)
(assert (= (* 2 x) (* 2 y)))
(assert (not (= x y)))
(check-sat)
