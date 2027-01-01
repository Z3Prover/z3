(declare-const x (_ FloatingPoint 3 3))
(assert (fp.isZero x))
(assert (not (= ((_ fp.to_ubv 2) RTZ x) #b00)))
(check-sat)
