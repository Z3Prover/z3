; def-axiom: a Tseitin clause of a Boolean connective
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (distinct x y z))
(assert (= x y))
(check-sat)
