; log tseitin or: the disjunction is an argument of P, so it is a term with its own Tseitin clauses
(declare-const x Int)
(declare-const y Int)
(declare-fun P (Bool) Bool)
(assert (P (or (> x 0) (> y 0))))
(assert (not (P false)))
(assert (< x 0))
(assert (< y 0))
(check-sat)
