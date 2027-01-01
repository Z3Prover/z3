(declare-const x (_ FloatingPoint 3 3))
(assert (fp.isZero x))
(assert (not (= (fp.to_real x) 0.0)))
(check-sat)
