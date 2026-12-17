; asserted: an assertion of the input
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (distinct x y z))
(assert (= x y))
(check-sat)
