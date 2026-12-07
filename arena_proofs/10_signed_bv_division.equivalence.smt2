; Native arena rewriter example: signed_bv_division
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (bvsdiv #xf9 #x03) #xfe) true)))
(check-sat)
