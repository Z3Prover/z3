; lemma: discharges the hypotheses of a refutation; the unit test keeps its subproof
(declare-const p Bool)
(declare-const a Real)
(declare-const b Real)
(assert (> (ite p a b) 2.0))
(assert (< a 1.0))
(assert (< b 1.0))
(check-sat)
