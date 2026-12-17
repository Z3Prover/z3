; mp: from p and p = q (or p => q), q
(declare-const p Bool)
(assert (and p (not p)))
(check-sat)
