; log rup: a clause that follows by unit propagation from earlier clauses
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-fun f (Int) Int)
(assert (= x y))
(assert (= y z))
(assert (not (= (f x) (f z))))
(check-sat)
