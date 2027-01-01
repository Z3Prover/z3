(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (! (P (+ x 0)) :pattern ((P (+ x 0))))))
(assert (not (P 0)))
(check-sat)
