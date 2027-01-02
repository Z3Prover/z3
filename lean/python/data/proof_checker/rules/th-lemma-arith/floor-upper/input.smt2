(declare-const r Real)
(assert (>= (- r (to_real (to_int r))) 1.0))
(check-sat)
