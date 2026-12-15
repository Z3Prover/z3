; Native arena rewriter example: polynomial_distribution
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (* (+ x 1) (+ x 1)) (+ (+ (* x x) (* 2 x)) 1))
   (= (+ (* (- 1) x) (+ x 1)) 1))))
(check-sat)
