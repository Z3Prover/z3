; quant-inst: instantiates a universal formula
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (and (forall ((x Int)) (P x)) (not (P 2))))
(check-sat)
