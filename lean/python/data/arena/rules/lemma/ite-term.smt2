; lemma: discharges the hypotheses of a refutation; the unit test keeps its subproof
(declare-const p Bool)
(declare-const x Int)
(declare-const y Int)
(assert (> (ite p x y) 3))
(assert (< x 0))
(assert (< y 0))
(check-sat)
