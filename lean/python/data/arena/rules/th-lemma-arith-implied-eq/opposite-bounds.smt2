; th-lemma arith implied-eq: an equality implied by arithmetic, for congruence
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (f x) (f y))))
(check-sat)
