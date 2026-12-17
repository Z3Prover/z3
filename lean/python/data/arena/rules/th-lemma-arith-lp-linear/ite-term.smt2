; th-lemma arith lp-linear: a linear combination of the LP solver's explanation
(declare-const p Bool)
(declare-const x Int)
(declare-const y Int)
(assert (> (ite p x y) 3))
(assert (< x 0))
(assert (< y 0))
(check-sat)
