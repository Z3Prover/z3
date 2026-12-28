(declare-const A (Array Int Int)) (declare-const i Int) (declare-const j Int)
(assert (= i j))
(assert (not (= (select A i) (select A j))))
(check-sat)
