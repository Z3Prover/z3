; unit-resolution: resolves a clause with unit literals
(declare-const p Bool)
(declare-const x Int)
(assert (= p (> x 0)))
(assert p)
(assert (< x 0))
(check-sat)
