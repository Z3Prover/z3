(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (= (+ (* 2 x) (* 2 y)) z))
(assert (or (= z 1) (= z 3)))
(check-sat)
