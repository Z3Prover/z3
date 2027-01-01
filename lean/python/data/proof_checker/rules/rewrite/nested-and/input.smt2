(declare-const p Bool) (declare-const q Bool)
(assert (and p (and q true)))
(assert (not q))
(check-sat)
