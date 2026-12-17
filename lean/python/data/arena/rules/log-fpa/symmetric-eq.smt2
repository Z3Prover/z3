; log fpa: fp.eq is symmetric on non-NaN values
(declare-const f (_ FloatingPoint 3 3))
(declare-const g (_ FloatingPoint 3 3))
(assert (fp.eq f g))
(assert (not (fp.eq g f)))
(assert (not (fp.isNaN f)))
(check-sat)
