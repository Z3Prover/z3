; log tseitin not: the negation is an argument of P, so it is a term with its own Tseitin clauses
(declare-const q Bool)
(declare-fun P (Bool) Bool)
(assert (P (not q)))
(assert (not (P false)))
(assert q)
(check-sat)
