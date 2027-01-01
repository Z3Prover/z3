(assert (exists ((x Real)) (and (> x 0.0) (< (* 2.0 x) 0.0))))
(check-sat)
