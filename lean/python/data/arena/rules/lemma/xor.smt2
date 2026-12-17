; lemma: discharges the hypotheses of a refutation; the unit test keeps its subproof
(declare-const p Bool)
(declare-const q Bool)
(assert (xor p q))
(assert (= p q))
(check-sat)
