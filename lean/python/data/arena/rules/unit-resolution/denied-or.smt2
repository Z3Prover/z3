; unit-resolution: resolves a clause with unit literals
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (not (or p q)))
(assert (or p r))
(assert (or (not r) q))
(check-sat)
