; def-axiom: a Tseitin clause of a Boolean connective
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (ite p q r))
(assert (not q))
(assert (not r))
(check-sat)
