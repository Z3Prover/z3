; Native arena rewriter example: integer_bv_addition
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= ((_ int_to_bv 3) (+ (ubv_to_int s) (ubv_to_int t))) (bvadd s t)) true)))
(check-sat)
