; lemma
(set-info :status unsat)
(set-logic AUFLIRA)
(declare-fun y () Real)
(declare-fun x () Int)
(assert
 (let ((?x8 (to_real x)))
 (< ?x8 y)))
(assert
 (< y (+ (to_real x) 1.0)))
(assert
 (not false))
(check-sat)
