(declare-const r Real)
(assert (<= (+ (to_real (to_int r)) 1.0) r))
(check-sat)
