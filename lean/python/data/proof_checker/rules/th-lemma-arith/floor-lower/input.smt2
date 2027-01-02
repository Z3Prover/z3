(declare-const r Real)
(assert (> (to_real (to_int r)) r))
(check-sat)
