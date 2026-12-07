; Native arena rewriter example: signed_multiplication_overflow
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (bvsmul_noovfl s t)
   (bvsle (bvmul (concat (concat (concat ((_ extract 2 2) s) ((_ extract 2 2) s)) ((_ extract
                     2
                     2)
                   s)) s)
                 (concat (concat (concat ((_ extract 2 2) t) ((_ extract 2 2) t)) ((_ extract
                     2
                     2)
                   t)) t))
          #b000011))))
(check-sat)
