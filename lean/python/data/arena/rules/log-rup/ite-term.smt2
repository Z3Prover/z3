; log rup: a clause that follows by unit propagation from earlier clauses
(declare-const p Bool)
(declare-const x Int)
(declare-const y Int)
(assert (> (ite p x y) 3))
(assert (< x 0))
(assert (< y 0))
(check-sat)
