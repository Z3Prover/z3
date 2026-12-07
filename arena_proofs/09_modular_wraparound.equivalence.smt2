; Native arena rewriter example: modular_wraparound
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (bvadd #xfa #x0a) #x04) true)))
(check-sat)
