; quant-inst: instantiates a universal formula
(declare-const x Int)
(declare-const y Int)
(declare-fun P (Int) Bool)
(assert (forall ((x Int) (y Int)) (P x)))
(assert (not (P 1)))
(check-sat)
