(declare-const x (_ FloatingPoint 3 3))
(assert (= x (_ +oo 3 3)))
(assert (not (fp.isInfinite x)))
(check-sat)
