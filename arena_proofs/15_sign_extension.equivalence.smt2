; Native arena rewriter example: sign_extension
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= ((_ sign_extend 3) s) (concat ((_ repeat 3) ((_ extract 2 2) s)) s)) true)))
(check-sat)
