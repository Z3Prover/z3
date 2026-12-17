; def-axiom: a Tseitin clause of a Boolean connective
(declare-const p Bool)
(declare-const q Bool)
(assert (xor p q))
(assert (= p q))
(check-sat)
