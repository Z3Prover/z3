; and-elim: a conjunct of a proved conjunction
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (and (forall ((x Int)) (P x)) (not (P 2))))
(check-sat)
