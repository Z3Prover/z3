; log tseitin iff: an equivalence of two arithmetic atoms under a disjunction
(declare-const x Int)
(declare-const y Int)
(declare-const p Bool)
(assert (or p (= (> x 0) (> y 0))))
(assert (not p))
(assert (> x 0))
(assert (< y 0))
(check-sat)
