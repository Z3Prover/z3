; Native arena rewriter example: extract_across_concat
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= ((_ extract 11 4) (concat b c))
      (concat ((_ extract 3 0) b) ((_ extract 7 4) c)))
   true)))
(check-sat)
