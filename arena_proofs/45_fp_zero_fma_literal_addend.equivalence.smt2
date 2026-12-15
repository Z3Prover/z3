; Native arena rewriter example: fp_zero_fma_literal_addend
(set-logic ALL)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun s () (_ BitVec 3))
(declare-fun t () (_ BitVec 3))
(declare-fun fp_x () (_ FloatingPoint 8 24))
(declare-fun fp_y () (_ FloatingPoint 8 24))
(declare-fun fp_condition () Bool)
(declare-fun fp_rounding () RoundingMode)
; Negation of the proof's equality; expected result: unsat.
(assert (not (= (= (fp.fma roundNearestTiesToEven
              (_ -zero 8 24)
              fp_x
              (fp #b0 #x7f #b00000000000000000000000))
      (ite (not (or (fp.isNaN fp_x) (fp.isInfinite fp_x)))
           (fp #b0 #x7f #b00000000000000000000000)
           (_ NaN 8 24)))
   true)))
(check-sat)
