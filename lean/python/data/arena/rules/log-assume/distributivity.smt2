; log assume: an input clause, implied by an assertion
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (or p (and q r)))
(assert (not p))
(assert (not q))
(check-sat)
