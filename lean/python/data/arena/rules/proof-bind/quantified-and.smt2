; proof-bind: a proof abstracted over bound variables
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (and (forall ((x Int)) (P x)) (not (P 2))))
(check-sat)
