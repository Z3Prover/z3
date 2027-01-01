(declare-const enabled Bool)
(assert (not enabled))
(assert (=> true enabled))
(check-sat)
