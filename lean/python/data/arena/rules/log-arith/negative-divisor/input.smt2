(declare-const x Int)
(assert (> (* (- 3) (div x (- 3))) x))
(check-sat)
