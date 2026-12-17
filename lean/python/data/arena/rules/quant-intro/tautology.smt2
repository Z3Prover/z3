; quant-intro: rewrites under a binder
(declare-const x Int)
(declare-fun P (Int) Bool)
(assert (not (forall ((x Int)) (or (P x) (not (P x))))))
(check-sat)
