; Native arena rewriter example: negative_integer_division
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (div (- 7) 3) (- 3)) true)))
(check-sat)
