(declare-const x (_ FloatingPoint 3 3))
(assert (fp.isInfinite x))
(assert (not (= ((_ extract 4 2) (fp.to_ieee_bv x)) #b111)))
(check-sat)
