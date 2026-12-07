; Native arena rewriter example: concat_to_integer
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (ubv_to_int (concat s t)) (+ (* 8 (ubv_to_int s)) (ubv_to_int t))) true)))
(check-sat)
