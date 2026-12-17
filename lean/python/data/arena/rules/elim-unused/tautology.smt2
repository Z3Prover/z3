; elim-unused: drops unused bound variables
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (not (forall ((x Int)) (or (P x) (not (P x))))))
(check-sat)
