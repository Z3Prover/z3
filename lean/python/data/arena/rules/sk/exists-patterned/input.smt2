(declare-fun P (Int) Bool)
(assert (exists ((x Int)) (! (P x) :pattern ((P x)))))
(assert (forall ((x Int)) (not (P x))))
(check-sat)
