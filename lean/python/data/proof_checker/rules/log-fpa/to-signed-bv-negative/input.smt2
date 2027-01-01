(declare-const x (_ FloatingPoint 3 3))
(assert (= x (fp #b1 #b011 #b00)))
(assert (not (= ((_ fp.to_sbv 2) RTZ x) #b11)))
(check-sat)
