; log rup: a clause that follows by unit propagation from earlier clauses
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (= x y))
(assert (not (= (f x) (f y))))
(check-sat)
