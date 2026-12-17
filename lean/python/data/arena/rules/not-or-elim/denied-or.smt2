; not-or-elim: a negated disjunct of a denied disjunction
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (not (or p q)))
(assert (or p r))
(assert (or (not r) q))
(check-sat)
