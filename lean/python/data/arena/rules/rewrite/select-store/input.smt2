(declare-const a (Array Int Int)) (declare-const x Int)
(assert (not (= (select (store a 0 x) 0) x)))
(check-sat)
