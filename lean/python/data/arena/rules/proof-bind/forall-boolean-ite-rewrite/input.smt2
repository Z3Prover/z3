(declare-fun P (Bool) Bool)
(assert (forall ((b Bool)) (P (ite b true false))))
(assert (not (P false)))
(check-sat)
