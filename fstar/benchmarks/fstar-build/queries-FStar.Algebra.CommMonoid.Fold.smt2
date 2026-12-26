; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(set-option :global-decls false)
(set-option :smt.mbqi false)
(set-option :auto_config false)
(set-option :produce-unsat-cores true)
(set-option :model true)
(set-option :smt.case_split 3)
(set-option :smt.relevancy 2)
(set-option :rewriter.enable_der false)
(set-option :rewriter.sort_disjunctions false)
(set-option :pi.decompose_patterns false)
(set-option :smt.arith.solver 6)


(declare-sort FString)
(declare-fun FString_constr_id (FString) Int)

(declare-sort Term)
(declare-sort Universe)
(declare-fun U_zero () Universe)
(declare-fun U_succ (Universe) Universe)
(declare-fun ulevel (Universe) Int)
(declare-fun Univ (Int) Universe)
(assert (= (ulevel U_zero) 0))
(assert (forall ((u Universe)) (! (= (ulevel (U_succ u)) (+ 1 (ulevel u))) :pattern ((ulevel (U_succ u))))))
(assert (forall ((u Universe)) (! (>= (ulevel u) 0) :pattern ((ulevel u)))))
(assert (forall ((u Universe)) (! (= (Univ (ulevel u)) u) :pattern ((ulevel u)))))
(assert (forall ((i Int)) (! (implies (>= i 0) (= (ulevel (Univ i)) i)) :pattern ((Univ i)))))
(declare-fun U_max (Universe Universe) Universe)
(assert (forall ((u1 Universe) (u2 Universe))
(! (= (U_max u1 u2)
(ite (<= (ulevel u1) (ulevel u2)) u2 u1))
:pattern ((U_max u1 u2)))))
(declare-fun U_unif (Int) Universe)
(declare-fun U_unknown () Universe)
(declare-fun Term_constr_id (Term) Int)
(declare-sort Dummy_sort)
(declare-fun Dummy_value () Dummy_sort)
(declare-datatypes () ((Fuel 
(ZFuel) 
(SFuel (prec Fuel)))))
(declare-fun MaxIFuel () Fuel)
(declare-fun MaxFuel () Fuel)
(declare-fun PreType (Term) Term)
(declare-fun Valid (Term) Bool)
(declare-fun HasTypeFuel (Fuel Term Term) Bool)
(define-fun HasTypeZ ((x Term) (t Term)) Bool
(HasTypeFuel ZFuel x t))
(define-fun HasType ((x Term) (t Term)) Bool
(HasTypeFuel MaxIFuel x t))
(declare-fun IsTotFun (Term) Bool)

                ;;fuel irrelevance
(assert (forall ((f Fuel) (x Term) (t Term))
(! (= (HasTypeFuel (SFuel f) x t)
(HasTypeZ x t))
:pattern ((HasTypeFuel (SFuel f) x t)))))
(declare-fun NoHoist (Term Bool) Bool)
;;no-hoist
(assert (forall ((dummy Term) (b Bool))
(! (= (NoHoist dummy b) b)
:pattern ((NoHoist dummy b)))))
(define-fun  IsTyped ((x Term)) Bool
(exists ((t Term)) (HasTypeZ x t)))
(declare-fun ApplyTF (Term Fuel) Term)
(declare-fun ApplyTT (Term Term) Term)
(declare-fun Prec (Term Term) Bool)
(assert (forall ((x Term) (y Term) (z Term))
(! (implies (and (Prec x y) (Prec y z)) (Prec x z))
:pattern ((Prec x z) (Prec x y)))))
(assert (forall ((x Term) (y Term))
(implies (Prec x y)
(not (Prec y x)))))
(declare-fun Closure (Term) Term)
(declare-fun ConsTerm (Term Term) Term)
(declare-fun ConsFuel (Fuel Term) Term)
(declare-fun Tm_uvar (Int) Term)
(define-fun Reify ((x Term)) Term x)
(declare-fun Prims.precedes (Universe Universe Term Term Term Term) Term)
(declare-fun Range_const (Int) Term)
(declare-fun _mul (Int Int) Int)
(declare-fun _div (Int Int) Int)
(declare-fun _mod (Int Int) Int)
(declare-fun __uu__PartialApp () Term)
(assert (forall ((x Int) (y Int)) (! (= (_mul x y) (* x y)) :pattern ((_mul x y)))))
(assert (forall ((x Int) (y Int)) (! (= (_div x y) (div x y)) :pattern ((_div x y)))))
(assert (forall ((x Int) (y Int)) (! (= (_mod x y) (mod x y)) :pattern ((_mod x y)))))
(declare-fun _rmul (Real Real) Real)
(declare-fun _rdiv (Real Real) Real)
(assert (forall ((x Real) (y Real)) (! (= (_rmul x y) (* x y)) :pattern ((_rmul x y)))))
(assert (forall ((x Real) (y Real)) (! (= (_rdiv x y) (/ x y)) :pattern ((_rdiv x y)))))
(define-fun Unreachable () Bool false); <start constructor FString_const>
; Constructor
(declare-fun FString_const (Int) FString)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 0 (FString_constr_id (FString_const @u0)))
    :pattern ((FString_const @u0))
    :qid constructor_distinct_FString_const))
  :named constructor_distinct_FString_const))
; Projector
(declare-fun FString_const_proj_0 (FString) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (FString_const_proj_0 (FString_const @u0)) @u0)
    :pattern ((FString_const @u0))
    :qid projection_inverse_FString_const_proj_0))
  :named projection_inverse_FString_const_proj_0))
; Discriminator definition
(define-fun is-FString_const ((__@u0 FString)) Bool
 (and (= (FString_constr_id __@u0) 0) (= __@u0 (FString_const (FString_const_proj_0 __@u0)))))
; </end constructor FString_const>
; <start constructor Tm_type>
; Constructor
(declare-fun Tm_type (Universe) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe))
   (! (= 2 (Term_constr_id (Tm_type @u0)))
    :pattern ((Tm_type @u0))
    :qid constructor_distinct_Tm_type))
  :named constructor_distinct_Tm_type))
; Projector
(declare-fun Tm_type_0 (Term) Universe)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe))
   (! (= (Tm_type_0 (Tm_type @u0)) @u0) :pattern ((Tm_type @u0)) :qid projection_inverse_Tm_type_0))
  :named projection_inverse_Tm_type_0))
; Discriminator definition
(define-fun is-Tm_type ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 2) (= __@x0 (Tm_type (Tm_type_0 __@x0)))))
; </end constructor Tm_type>
; <start constructor Tm_arrow>
; Constructor
(declare-fun Tm_arrow (Int) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 3 (Term_constr_id (Tm_arrow @u0)))
    :pattern ((Tm_arrow @u0))
    :qid constructor_distinct_Tm_arrow))
  :named constructor_distinct_Tm_arrow))
; Projector
(declare-fun Tm_arrow_id (Term) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (Tm_arrow_id (Tm_arrow @u0)) @u0)
    :pattern ((Tm_arrow @u0))
    :qid projection_inverse_Tm_arrow_id))
  :named projection_inverse_Tm_arrow_id))
; Discriminator definition
(define-fun is-Tm_arrow ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 3) (= __@x0 (Tm_arrow (Tm_arrow_id __@x0)))))
; </end constructor Tm_arrow>
; <start constructor Tm_unit>
; Constructor
(declare-fun Tm_unit () Term)
; Constructor distinct
;;; Fact-ids: 
(assert (! (= 6 (Term_constr_id Tm_unit)) :named constructor_distinct_Tm_unit))
; Discriminator definition
(define-fun is-Tm_unit ((__@x0 Term)) Bool (and (= (Term_constr_id __@x0) 6) (= __@x0 Tm_unit)))
; </end constructor Tm_unit>
; <start constructor BoxInt>
; Constructor
(declare-fun BoxInt (Int) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 7 (Term_constr_id (BoxInt @u0))) :pattern ((BoxInt @u0)) :qid constructor_distinct_BoxInt))
  :named constructor_distinct_BoxInt))
; Projector
(declare-fun BoxInt_proj_0 (Term) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (BoxInt_proj_0 (BoxInt @u0)) @u0)
    :pattern ((BoxInt @u0))
    :qid projection_inverse_BoxInt_proj_0))
  :named projection_inverse_BoxInt_proj_0))
; Discriminator definition
(define-fun is-BoxInt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 7) (= __@x0 (BoxInt (BoxInt_proj_0 __@x0)))))
; </end constructor BoxInt>
; <start constructor BoxBool>
; Constructor
(declare-fun BoxBool (Bool) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Bool))
   (! (= 8 (Term_constr_id (BoxBool @u0)))
    :pattern ((BoxBool @u0))
    :qid constructor_distinct_BoxBool))
  :named constructor_distinct_BoxBool))
; Projector
(declare-fun BoxBool_proj_0 (Term) Bool)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Bool))
   (! (= (BoxBool_proj_0 (BoxBool @u0)) @u0)
    :pattern ((BoxBool @u0))
    :qid projection_inverse_BoxBool_proj_0))
  :named projection_inverse_BoxBool_proj_0))
; Discriminator definition
(define-fun is-BoxBool ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 8) (= __@x0 (BoxBool (BoxBool_proj_0 __@x0)))))
; </end constructor BoxBool>
; <start constructor BoxString>
; Constructor
(declare-fun BoxString (FString) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 FString))
   (! (= 9 (Term_constr_id (BoxString @u0)))
    :pattern ((BoxString @u0))
    :qid constructor_distinct_BoxString))
  :named constructor_distinct_BoxString))
; Projector
(declare-fun BoxString_proj_0 (Term) FString)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 FString))
   (! (= (BoxString_proj_0 (BoxString @u0)) @u0)
    :pattern ((BoxString @u0))
    :qid projection_inverse_BoxString_proj_0))
  :named projection_inverse_BoxString_proj_0))
; Discriminator definition
(define-fun is-BoxString ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 9) (= __@x0 (BoxString (BoxString_proj_0 __@x0)))))
; </end constructor BoxString>
; <start constructor BoxReal>
; Constructor
(declare-fun BoxReal (Real) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Real))
   (! (= 10 (Term_constr_id (BoxReal @u0)))
    :pattern ((BoxReal @u0))
    :qid constructor_distinct_BoxReal))
  :named constructor_distinct_BoxReal))
; Projector
(declare-fun BoxReal_proj_0 (Term) Real)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Real))
   (! (= (BoxReal_proj_0 (BoxReal @u0)) @u0)
    :pattern ((BoxReal @u0))
    :qid projection_inverse_BoxReal_proj_0))
  :named projection_inverse_BoxReal_proj_0))
; Discriminator definition
(define-fun is-BoxReal ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 10) (= __@x0 (BoxReal (BoxReal_proj_0 __@x0)))))
; </end constructor BoxReal>
; <start constructor LexCons>
; Constructor
(declare-fun LexCons (Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 11 (Term_constr_id (LexCons @x0 @x1 @x2)))
    :pattern ((LexCons @x0 @x1 @x2))
    :qid constructor_distinct_LexCons))
  :named constructor_distinct_LexCons))
; Projector
(declare-fun LexCons_0 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_0 (LexCons @x0 @x1 @x2)) @x0)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_0))
  :named projection_inverse_LexCons_0))
; Projector
(declare-fun LexCons_1 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_1 (LexCons @x0 @x1 @x2)) @x1)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_1))
  :named projection_inverse_LexCons_1))
; Projector
(declare-fun LexCons_2 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_2 (LexCons @x0 @x1 @x2)) @x2)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_2))
  :named projection_inverse_LexCons_2))
; Discriminator definition
(define-fun is-LexCons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 11)
  (= __@x0 (LexCons (LexCons_0 __@x0) (LexCons_1 __@x0) (LexCons_2 __@x0)))))
; </end constructor LexCons>
(declare-fun Prims.precedes@tok (Universe Universe) Term)
(assert
(forall ((u0 Universe) (u1 Universe) (@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
(! (= (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Prims.precedes@tok u0 u1) @x0) @x1) @x2) @x3)
(Prims.precedes u0 u1 @x0 @x1 @x2 @x3))
:pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (Prims.precedes@tok u0 u1) @x0) @x1) @x2) @x3)))))

(define-fun is-Prims.LexCons ((t Term)) Bool 
(is-LexCons t))
(declare-fun Prims.lex_t () Term)
(declare-fun LexTop () Term)
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term) (x1 Term) (x2 Term) (y1 Term) (y2 Term))
(iff (Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t (LexCons t1 x1 x2) (LexCons t2 y1 y2)))
(or (Valid (Prims.precedes u0 u1 t1 t2 x1 y1))
(and (= x1 y1)
(Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t x2 y2)))))))
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term) (e1 Term) (e2 Term))
(! (iff (Valid (Prims.precedes u0 u1 t1 t2 e1 e2))
(Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t e1 e2)))
:pattern (Prims.precedes u0 u1 t1 t2 e1 e2))))
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term))
(! (iff (Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t t1 t2)) 
(Prec t1 t2))
:pattern ((Prims.precedes u0 u1 Prims.lex_t Prims.lex_t t1 t2)))))
(assert (forall ((u Universe) (t Term))
(! (iff (HasType (Tm_type u) t)
(= t (Tm_type (U_succ u))))
:pattern ((HasType (Tm_type u) t)))))

(declare-fun FStar.IntegerIntervals.counter_for (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.greater_than (Term) Term)
(declare-fun FStar.IntegerIntervals.ifrom_ito (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_condition (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_size (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_type (Term Term) Term)
(declare-fun FStar.IntegerIntervals.not_less_than (Term) Term)
(declare-fun FStar.IntegerIntervals.under (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: FStar.IntegerIntervals.ifrom_ito n0 nk -> c
(declare-fun Tm_arrow_aa428c82047382bf4b22028bc83c60fe (Term Term Term Universe) Term)
(declare-fun Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_aa428c82047382bf4b22028bc83c60fe
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,25-114,46); use=FStar.Seq.Permutation.fsti(114,31-114,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Seq.Permutation.fsti(113,25-114,46); use=FStar.Seq.Permutation.fsti(114,31-114,51)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.IntegerIntervals.ifrom_ito @x1 @x2))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aa428c82047382bf4b22028bc83c60fe.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x1 @x2 @x3 @u4)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aa428c82047382bf4b22028bc83c60fe))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_aa428c82047382bf4b22028bc83c60fe))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; bool inversion
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.bool) (is-BoxBool @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.bool))
    :qid bool_inversion))
  :named bool_inversion))
; bool typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (forall ((@u0 Bool))
   (! (HasType (BoxBool @u0) Prims.bool) :pattern ((BoxBool @u0)) :qid bool_typing))
  :named bool_typing))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for FStar.IntegerIntervals.counter_for
;;; Fact-ids: Name FStar.IntegerIntervals.counter_for; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(58,5-58,16); use=FStar.IntegerIntervals.fst(58,5-58,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IntegerIntervals.counter_for @x0 @x1 @x2)
     (FStar.IntegerIntervals.under (FStar.IntegerIntervals.interval_size @x0 @x1 @x2)))
    :pattern ((FStar.IntegerIntervals.counter_for @x0 @x1 @x2))
    :qid equation_FStar.IntegerIntervals.counter_for))
  :named equation_FStar.IntegerIntervals.counter_for))
; Equation for FStar.IntegerIntervals.greater_than
;;; Fact-ids: Name FStar.IntegerIntervals.greater_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(24,5-24,17); use=FStar.IntegerIntervals.fst(24,5-24,17)
  (forall ((@x0 Term))
   (! (= (FStar.IntegerIntervals.greater_than @x0) (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x0))
    :pattern ((FStar.IntegerIntervals.greater_than @x0))
    :qid equation_FStar.IntegerIntervals.greater_than))
  :named equation_FStar.IntegerIntervals.greater_than))
; Equation for FStar.IntegerIntervals.ifrom_ito
;;; Fact-ids: Name FStar.IntegerIntervals.ifrom_ito; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(44,5-44,14); use=FStar.IntegerIntervals.fst(44,5-44,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.ifrom_ito @x0 @x1)
     (FStar.IntegerIntervals.interval @x0 (Prims.op_Addition @x1 (BoxInt 1))))
    :pattern ((FStar.IntegerIntervals.ifrom_ito @x0 @x1))
    :qid equation_FStar.IntegerIntervals.ifrom_ito))
  :named equation_FStar.IntegerIntervals.ifrom_ito))
; Equation for FStar.IntegerIntervals.interval
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval @x0 @x1)
     (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval))
  :named equation_FStar.IntegerIntervals.interval))
; Equation for FStar.IntegerIntervals.interval_condition
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2)
     (Prims.op_AmpAmp (Prims.op_LessThanOrEqual @x0 @x2) (Prims.op_LessThan @x2 @x1)))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid equation_FStar.IntegerIntervals.interval_condition))
  :named equation_FStar.IntegerIntervals.interval_condition))
; Equation for FStar.IntegerIntervals.interval_size
;;; Fact-ids: Name FStar.IntegerIntervals.interval_size; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(54,4-54,17); use=FStar.IntegerIntervals.fst(54,4-54,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IntegerIntervals.interval_size @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x1 @x0)))
      (ite (= @lb3 (BoxBool true)) (Prims.op_Subtraction @x1 @x0) (BoxInt 0))))
    :pattern ((FStar.IntegerIntervals.interval_size @x0 @x1 @x2))
    :qid equation_FStar.IntegerIntervals.interval_size))
  :named equation_FStar.IntegerIntervals.interval_size))
; Equation for FStar.IntegerIntervals.interval_type
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval_type @x0 @x1)
     (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval_type))
  :named equation_FStar.IntegerIntervals.interval_type))
; Equation for FStar.IntegerIntervals.not_less_than
;;; Fact-ids: Name FStar.IntegerIntervals.not_less_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(25,5-25,18); use=FStar.IntegerIntervals.fst(25,5-25,18)
  (forall ((@x0 Term))
   (! (=
     (FStar.IntegerIntervals.not_less_than @x0)
     (FStar.IntegerIntervals.greater_than (Prims.op_Subtraction @x0 (BoxInt 1))))
    :pattern ((FStar.IntegerIntervals.not_less_than @x0))
    :qid equation_FStar.IntegerIntervals.not_less_than))
  :named equation_FStar.IntegerIntervals.not_less_than))
; Equation for FStar.IntegerIntervals.under
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.IntegerIntervals.under @x0) (FStar.IntegerIntervals.interval (BoxInt 0) @x0))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid equation_FStar.IntegerIntervals.under))
  :named equation_FStar.IntegerIntervals.under))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_25948cf2cb84e8edfffe30eaf3d63408
;;; Fact-ids: Name FStar.IntegerIntervals.greater_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(24,29-24,39); use=FStar.IntegerIntervals.fst(24,29-24,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x0))))
    :qid haseqTm_refine_25948cf2cb84e8edfffe30eaf3d63408))
  :named haseqTm_refine_25948cf2cb84e8edfffe30eaf3d63408))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_97ae7a69cd5f02d44d6644f169486ebb
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))))
    :qid haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_fcf1a3596fffd49dd2e91f2678358f19
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))))
    :qid haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; int inversion
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.int) (is-BoxInt @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.int))
    :qid int_inversion))
  :named int_inversion))
; int typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Int)) (! (HasType (BoxInt @u0) Prims.int) :pattern ((BoxInt @u0)) :qid int_typing))
  :named int_typing))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_aa428c82047382bf4b22028bc83c60fe
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,25-114,46); use=FStar.Seq.Permutation.fsti(114,31-114,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_aa428c82047382bf4b22028bc83c60fe))
  :named kinding_Tm_arrow_aa428c82047382bf4b22028bc83c60fe))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
; refinement_interpretation
;;; Fact-ids: Name FStar.IntegerIntervals.greater_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(24,29-24,39); use=FStar.IntegerIntervals.fst(24,29-24,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.IntegerIntervals.fst(24,35-24,38)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x2)))
    :qid refinement_interpretation_Tm_refine_25948cf2cb84e8edfffe30eaf3d63408))
  :named refinement_interpretation_Tm_refine_25948cf2cb84e8edfffe30eaf3d63408))
; refinement_interpretation
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
    :qid refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
  :named refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement_interpretation
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.IntegerIntervals.fst(35,42-35,78)
      (= @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
; refinement_interpretation
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! ;; def=Prims.fst(90,14-90,31); use=Prims.fst(90,14-90,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9d6af3f3535473623f7aec2f0501897f)
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (Valid
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Prims.hasEq U_zero @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9d6af3f3535473623f7aec2f0501897f))
    :qid refinement_interpretation_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
  :named refinement_interpretation_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement_interpretation
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.IntegerIntervals.fst(35,53-35,77)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.greater_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(24,29-24,39); use=FStar.IntegerIntervals.fst(24,29-24,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_25948cf2cb84e8edfffe30eaf3d63408 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_25948cf2cb84e8edfffe30eaf3d63408))
  :named refinement_kinding_Tm_refine_25948cf2cb84e8edfffe30eaf3d63408))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.counter_for; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(58,5-58,16); use=FStar.IntegerIntervals.fst(58,5-58,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      (HasType @x1 Prims.int)
      (HasType @x2 (FStar.IntegerIntervals.interval_type @x0 @x1)))
     (HasType
      (FStar.IntegerIntervals.counter_for @x0 @x1 @x2)
      (FStar.IntegerIntervals.interval_type
       (BoxInt 0)
       (FStar.IntegerIntervals.interval_size @x0 @x1 @x2))))
    :pattern ((FStar.IntegerIntervals.counter_for @x0 @x1 @x2))
    :qid typing_FStar.IntegerIntervals.counter_for))
  :named typing_FStar.IntegerIntervals.counter_for))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.greater_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(24,5-24,17); use=FStar.IntegerIntervals.fst(24,5-24,17)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.IntegerIntervals.greater_than @x0) (Tm_type U_zero)))
    :pattern ((FStar.IntegerIntervals.greater_than @x0))
    :qid typing_FStar.IntegerIntervals.greater_than))
  :named typing_FStar.IntegerIntervals.greater_than))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.ifrom_ito; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(44,5-44,14); use=FStar.IntegerIntervals.fst(44,5-44,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType
      (FStar.IntegerIntervals.ifrom_ito @x0 @x1)
      (FStar.IntegerIntervals.interval_type @x0 (Prims.op_Addition @x1 (BoxInt 1)))))
    :pattern ((FStar.IntegerIntervals.ifrom_ito @x0 @x1))
    :qid typing_FStar.IntegerIntervals.ifrom_ito))
  :named typing_FStar.IntegerIntervals.ifrom_ito))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType
      (FStar.IntegerIntervals.interval @x0 @x1)
      (FStar.IntegerIntervals.interval_type @x0 @x1)))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval))
  :named typing_FStar.IntegerIntervals.interval))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid typing_FStar.IntegerIntervals.interval_condition))
  :named typing_FStar.IntegerIntervals.interval_condition))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_size; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(54,4-54,17); use=FStar.IntegerIntervals.fst(54,4-54,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      (HasType @x1 Prims.int)
      (HasType @x2 (FStar.IntegerIntervals.interval_type @x0 @x1)))
     (HasType (FStar.IntegerIntervals.interval_size @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.IntegerIntervals.interval_size @x0 @x1 @x2))
    :qid typing_FStar.IntegerIntervals.interval_size))
  :named typing_FStar.IntegerIntervals.interval_size))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_type @x0 @x1) (Tm_type (U_succ U_zero))))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval_type))
  :named typing_FStar.IntegerIntervals.interval_type))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.not_less_than; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(25,5-25,18); use=FStar.IntegerIntervals.fst(25,5-25,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.IntegerIntervals.not_less_than @x0) (Tm_type U_zero)))
    :pattern ((FStar.IntegerIntervals.not_less_than @x0))
    :qid typing_FStar.IntegerIntervals.not_less_than))
  :named typing_FStar.IntegerIntervals.not_less_than))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (FStar.IntegerIntervals.under @x0)
      (FStar.IntegerIntervals.interval_type (BoxInt 0) @x0)))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid typing_FStar.IntegerIntervals.under))
  :named typing_FStar.IntegerIntervals.under))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
; free var typing
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,5-86,10); use=Prims.fst(86,5-86,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.hasEq @u0 @x1) Prims.prop))
    :pattern ((Prims.hasEq @u0 @x1))
    :qid typing_Prims.hasEq))
  :named typing_Prims.hasEq))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Addition @x0 @x1) Prims.int))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid typing_Prims.op_Addition))
  :named typing_Prims.op_Addition))
; free var typing
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
(push) ;; push{1
; universe local constant
(declare-fun uu___119 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (c: Type)
;   (n0: Prims.int)
;   (nk: FStar.IntegerIntervals.not_less_than n0)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c))
;   (a: FStar.IntegerIntervals.ifrom_ito n0 nk)
;   (b: FStar.IntegerIntervals.ifrom_ito a nk).
;   (* - Could not prove post-condition *)
;   forall (i: FStar.IntegerIntervals.counter_for (FStar.IntegerIntervals.ifrom_ito a b)).
;     (* - Could not prove post-condition *)
;     FStar.IntegerIntervals.interval_condition n0 (nk + 1) (n0 + i)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let init_func_from_expr’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___119))
       (HasType @x1 Prims.int)
       (HasType @x2 (FStar.IntegerIntervals.not_less_than @x1))
       (HasType @x3 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x1 @x2 @x0 uu___119))
       (HasType @x4 (FStar.IntegerIntervals.ifrom_ito @x1 @x2))
       (HasType @x5 (FStar.IntegerIntervals.ifrom_ito @x4 @x2)))
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(43,4-43,57); use=FStar.Algebra.CommMonoid.Fold.fsti(43,4-43,57)
      (forall ((@x6 Term))
       (! (implies
         (HasType
          @x6
          (FStar.IntegerIntervals.counter_for
           @x4
           (Prims.op_Addition @x5 (BoxInt 1))
           (FStar.IntegerIntervals.ifrom_ito @x4 @x5)))
         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(43,49-43,57)
         (or
          label_1
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(43,49-43,57)
          (BoxBool_proj_0
           (FStar.IntegerIntervals.interval_condition
            @x1
            (Prims.op_Addition @x2 (BoxInt 1))
            (Prims.op_Addition @x1 @x6)))))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.init_func_from_expr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Algebra.CommMonoid.Equiv.CM
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@congruence (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@unit (Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm (Universe Term Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult unit x) x)
(declare-fun Tm_arrow_6c5500042885b9cc1eced46408a1056f (Term Universe Term Term Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; x: a -> y: a -> z: a -> w: a   -> FStar.Pervasives.Lemma (requires eq.eq x z /\ eq.eq y w) (ensures eq.eq (mult x y) (mult z w))
(declare-fun Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 (Universe Term Term Term) Term)
; x: a -> y: a -> z: a   -> FStar.Pervasives.Lemma (ensures eq.eq (mult (mult x y) z) (mult x (mult y z)))
(declare-fun Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 (Term Universe Term Term) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult x y) (mult y x))
(declare-fun Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_079809d6a4568acb4adbe11585a669ef (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun
 Tm_refine_d70b7477cee9e214d3da094d85921d96
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun
 Tm_refine_ed6514ea2e57229a44a63744c80130cd
 (Universe Term Term Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 189)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.CM
    (FStar.Algebra.CommMonoid.Equiv.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@congruence __@x0)))))
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.EQ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.EQ
    (FStar.Algebra.CommMonoid.Equiv.EQ_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
  :named @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
; interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x5)
            @x7))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x6)
            @x8))
          (HasType @x5 @x2)
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u1 @x2 @x3 @x5 @x7 @x6 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x2) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.3))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1) (HasType @x7 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b85d2a162d78f833de0a4223b666960d @x1 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x5) @x6))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_08c147be678c982b4c352f75d8eec630 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x2) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u1 @x2 @x3))
     (and
      ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u1 @x2 @x3)))
    :qid Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Assumption: FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x3 @x1)
            (HasType @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x5 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3))
            (HasType @x6 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4))
            (HasType @x7 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4))
            (HasType @x8 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
; Assumption: FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
            (HasType @x3 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0))
            (HasType @x4 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0))
            (HasType @x5 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))
           (and
            (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     189
     (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 168 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x10))
      (HasTypeFuel @u0 @x4 @x10)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x10 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x10 @u1 @x11 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x10 @x11 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x7 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x7 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x7 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x7 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x2 @u1 @x3 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x2 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x2 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
; Equation for Prims.pure_post
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(282,4-282,13); use=Prims.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.pure_post @u0 @x1) (Prims.pure_post_ @u0 @x1 Prims.l_True))
    :pattern ((Prims.pure_post @u0 @x1))
    :qid equation_Prims.pure_post))
  :named equation_Prims.pure_post))
; Equation for Prims.pure_post'
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,4-281,14); use=Prims.fst(281,4-281,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.pure_post_ @u0 @x1 @x2) (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x2 @x1))
    :pattern ((Prims.pure_post_ @u0 @x1 @x2))
    :qid equation_Prims.pure_post_))
  :named equation_Prims.pure_post_))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 169 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.CM_@a @x1))
      (= @x4 (FStar.Algebra.CommMonoid.Equiv.CM_@eq @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.EQ @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.EQ_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.EQ_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0)
     (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_079809d6a4568acb4adbe11585a669ef
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
  :named haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
; haseq for Tm_refine_08c147be678c982b4c352f75d8eec630
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_08c147be678c982b4c352f75d8eec630))
  :named haseqTm_refine_08c147be678c982b4c352f75d8eec630))
; haseq for Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1))))
    :qid haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; haseq for Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; haseq for Tm_refine_b85d2a162d78f833de0a4223b666960d
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2))))
    :qid haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
  :named haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
; haseq for Tm_refine_d70b7477cee9e214d3da094d85921d96
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
  :named haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
; haseq for Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2))))
    :qid haseqTm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named haseqTm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; haseq for Tm_refine_ed6514ea2e57229a44a63744c80130cd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.1))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      (HasType (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.2)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@0
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@a
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@associativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@congruence
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@eq
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@identity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@a
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
             (ApplyTT (ApplyTT @x2 @x3) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
            (ApplyTT (ApplyTT @x2 @x3) @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             (ApplyTT (ApplyTT @x5 @x7) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
             (ApplyTT (ApplyTT @x2 @x4) @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 (ApplyTT (ApplyTT @x5 @x6) @x7)) @x8))
             (ApplyTT (ApplyTT @x5 @x6) (ApplyTT (ApplyTT @x5 @x7) @x8)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
           (= @x9 @x1)))
         :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement_interpretation
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(281,26-281,29); use=Prims.fst(281,44-281,47)
      (Valid
       ;; def=Prims.fst(281,26-281,29); use=Prims.fst(281,44-281,47)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_interpretation_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x5)
          @x6))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x7)
          @x8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (forall ((@x10 Term))
         (! (implies
           (and
            (HasType @x10 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT (ApplyTT @x9 @x5) @x7))
              (ApplyTT (ApplyTT @x9 @x6) @x8))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
            (= @x10 @x1)))
          :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2)
     (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1)
     (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
      (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_Equality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid typing_Prims.op_Equality))
  :named typing_Prims.op_Equality))
; free var typing
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(282,4-282,13); use=Prims.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.pure_post @u0 @x1) (Tm_type @u0)))
    :pattern ((Prims.pure_post @u0 @x1))
    :qid typing_Prims.pure_post))
  :named typing_Prims.pure_post))
; free var typing
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,4-281,14); use=Prims.fst(281,4-281,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.prop))
     (HasType (Prims.pure_post_ @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Prims.pure_post_ @u0 @x1 @x2))
    :qid typing_Prims.pure_post_))
  :named typing_Prims.pure_post_))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; unit inversion
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.unit) (= @x1 Tm_unit))
    :pattern ((HasTypeFuel @u0 @x1 Prims.unit))
    :qid unit_inversion))
  :named unit_inversion))
; unit typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Tm_unit Prims.unit) :named unit_typing))
; well-founded ordering on nat (alt)
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (> (BoxInt_proj_0 @x1) 0)
      (>= (BoxInt_proj_0 @x2) 0)
      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 @x1)))
    :qid well-founded-ordering-on-nat))
  :named well-founded-ordering-on-nat))
(push) ;; push{1
; universe local constant
(declare-fun uu___319 () Universe)
; c : Type (Type)
(declare-fun x_8fe11045cad05e4db61334196a77eeea_1 () Term)
; binder_x_8fe11045cad05e4db61334196a77eeea_1
;;; Fact-ids: 
(assert
 (! (HasType x_8fe11045cad05e4db61334196a77eeea_1 (Tm_type uu___319))
  :named binder_x_8fe11045cad05e4db61334196a77eeea_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_c35e9ea35c99c59727120fb70df3c065_2 () Term)
; binder_x_c35e9ea35c99c59727120fb70df3c065_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_c35e9ea35c99c59727120fb70df3c065_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
  :named binder_x_c35e9ea35c99c59727120fb70df3c065_2))
; cm : FStar.Algebra.CommMonoid.Equiv.cm c eq (FStar.Algebra.CommMonoid.Equiv.cm c eq)
(declare-fun x_7213e4d4b093247d7374e2458a8698cc_3 () Term)
; binder_x_7213e4d4b093247d7374e2458a8698cc_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_7213e4d4b093247d7374e2458a8698cc_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___319
    x_8fe11045cad05e4db61334196a77eeea_1
    x_c35e9ea35c99c59727120fb70df3c065_2))
  :named binder_x_7213e4d4b093247d7374e2458a8698cc_3))
; a : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_4 () Term)
; binder_x_ae567c2fb75be05905677af440075565_4
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_4 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_4))
; b : FStar.IntegerIntervals.not_less_than a (FStar.IntegerIntervals.not_less_than a)
(declare-fun x_64adf08d2b2db30b4ad332da089b0fde_5 () Term)
; binder_x_64adf08d2b2db30b4ad332da089b0fde_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_64adf08d2b2db30b4ad332da089b0fde_5
   (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
  :named binder_x_64adf08d2b2db30b4ad332da089b0fde_5))
; expr : _: FStar.IntegerIntervals.ifrom_ito a b -> c (_: FStar.IntegerIntervals.ifrom_ito a b -> c)
(declare-fun x_33b08ded6004f8d2e87dc9b8b70e0050_6 () Term)
; _: ifrom_ito a b -> c
(declare-fun Tm_arrow_e9917b874ab7aae626559f36385ad43c (Universe) Term)
; kinding_Tm_arrow_e9917b874ab7aae626559f36385ad43c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,14-39,35); use=FStar.Algebra.CommMonoid.Fold.fst(39,20-39,40)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
  :named kinding_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,14-39,35); use=FStar.Algebra.CommMonoid.Fold.fst(39,20-39,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
; interpretation_Tm_arrow_e9917b874ab7aae626559f36385ad43c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,14-39,35); use=FStar.Algebra.CommMonoid.Fold.fst(39,20-39,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,14-39,35); use=FStar.Algebra.CommMonoid.Fold.fst(39,20-39,40)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5))
         (HasType (ApplyTT @x0 @x2) x_8fe11045cad05e4db61334196a77eeea_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e9917b874ab7aae626559f36385ad43c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9917b874ab7aae626559f36385ad43c @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e9917b874ab7aae626559f36385ad43c))
; binder_x_33b08ded6004f8d2e87dc9b8b70e0050_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_33b08ded6004f8d2e87dc9b8b70e0050_6
   (Tm_arrow_e9917b874ab7aae626559f36385ad43c uu___319))
  :named binder_x_33b08ded6004f8d2e87dc9b8b70e0050_6))

(declare-fun Tm_refine_0001e84840b33ed8c8f2b3c808148a35 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0001e84840b33ed8c8f2b3c808148a35))
  :named refinement_kinding_Tm_refine_0001e84840b33ed8c8f2b3c808148a35))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x4 @x3 @x5 @u2))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
      (Valid
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction @x3 @x4)
        (Prims.op_Subtraction
         x_64adf08d2b2db30b4ad332da089b0fde_5
         x_ae567c2fb75be05905677af440075565_4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0001e84840b33ed8c8f2b3c808148a35))
  :named refinement_interpretation_Tm_refine_0001e84840b33ed8c8f2b3c808148a35))
; haseq for Tm_refine_0001e84840b33ed8c8f2b3c808148a35
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x2 @x1 @x3 @u0))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0001e84840b33ed8c8f2b3c808148a35))
  :named haseqTm_refine_0001e84840b33ed8c8f2b3c808148a35))
(declare-fun FStar.Algebra.CommMonoid.Fold.fold (Universe Term Term Term Term Term Term) Term)


; cm: CE.cm c eq -> a: int -> b: not_less_than a -> expr: (_: ifrom_ito a b -> c){b - a << b - a}   -> Tot c
(declare-fun Tm_arrow_3c8658a260d61127368b64d18becee48 (Universe) Term)
; kinding_Tm_arrow_3c8658a260d61127368b64d18becee48
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3c8658a260d61127368b64d18becee48 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_3c8658a260d61127368b64d18becee48 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3c8658a260d61127368b64d18becee48))
  :named kinding_Tm_arrow_3c8658a260d61127368b64d18becee48))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3c8658a260d61127368b64d18becee48 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3c8658a260d61127368b64d18becee48 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_3c8658a260d61127368b64d18becee48))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_3c8658a260d61127368b64d18becee48))
; interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3c8658a260d61127368b64d18becee48 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3))
          (HasType @x5 Prims.int)
          (HasType @x6 (FStar.IntegerIntervals.not_less_than @x5))
          (HasType @x7 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u1 @x6 @x5 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
          @x2))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.2))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.3))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.4))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3))
          (HasType @x5 Prims.int))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.5))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-43,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3))
          (HasType @x5 Prims.int)
          (HasType @x6 (FStar.IntegerIntervals.not_less_than @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3c8658a260d61127368b64d18becee48 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_3c8658a260d61127368b64d18becee48))
(declare-fun FStar.Algebra.CommMonoid.Fold.fold@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Fold.fold@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5)
        @x6)
       (FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Fold.fold@tok @u0) @x1) @x2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Fold.fold.1))
    :pattern ((FStar.Algebra.CommMonoid.Fold.fold@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Fold.fold))
  :named token_correspondence_FStar.Algebra.CommMonoid.Fold.fold))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Fold.fold@tok @u0)
     (Tm_arrow_3c8658a260d61127368b64d18becee48 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Fold.fold@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Fold.fold))
  :named function_token_typing_FStar.Algebra.CommMonoid.Fold.fold))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 Prims.int)
      (HasType @x5 (FStar.IntegerIntervals.not_less_than @x4))
      (HasType @x6 (Tm_refine_0001e84840b33ed8c8f2b3c808148a35 @u0 @x5 @x4 @x1)))
     (HasType (FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.CommMonoid.Fold.fold))
  :named typing_FStar.Algebra.CommMonoid.Fold.fold))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (k: Prims.pure_post c).
;   (forall (x: c). {:pattern Prims.guard_free (k x)} k x) ==>
;   (b = a == true ==> b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;   (~(b = a = true) ==>
;     (forall (b: Prims.bool).
;         b = a == b ==>
;         b - 1 > a - 1 /\
;         (forall (return_val: FStar.IntegerIntervals.not_less_than a).
;             return_val == b - 1 ==>
;             (forall (t: Prims.int).
;                 FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                 FStar.IntegerIntervals.interval_condition a (b + 1) t) /\ b - 1 - a << b - a /\
;             (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                 expr == any_result ==>
;                 (forall (any_result: c).
;                     FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr == any_result ==>
;                     b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
      (and
       (implies
        (and
         ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,7-42,12); use=FStar.Algebra.CommMonoid.Fold.fst(42,7-42,12)
         (=
          (Prims.op_Equality
           Prims.int
           x_64adf08d2b2db30b4ad332da089b0fde_5
           x_ae567c2fb75be05905677af440075565_4)
          (BoxBool true))
         ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(42,23-42,24)
         (>
          (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
          (BoxInt_proj_0 (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1)))))
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(42,23-42,24)
        (or
         label_1
         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(42,23-42,24)
         (BoxBool_proj_0
          (FStar.IntegerIntervals.interval_condition
           x_ae567c2fb75be05905677af440075565_4
           (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
           x_64adf08d2b2db30b4ad332da089b0fde_5))))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
        (not
         ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,7-42,12); use=FStar.Algebra.CommMonoid.Fold.fst(42,7-42,12)
         (=
          (Prims.op_Equality
           Prims.int
           x_64adf08d2b2db30b4ad332da089b0fde_5
           x_ae567c2fb75be05905677af440075565_4)
          (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,7-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,7-43,48)
            (=
             (Prims.op_Equality
              Prims.int
              x_64adf08d2b2db30b4ad332da089b0fde_5
              x_ae567c2fb75be05905677af440075565_4)
             @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
           (and
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(43,20-43,25)
            (or
             label_2
             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(43,20-43,25)
             (>
              (BoxInt_proj_0 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1)))
              (BoxInt_proj_0 (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1)))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
                (= @x2 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
               (and
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.int)
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                    (BoxBool_proj_0
                     (FStar.IntegerIntervals.interval_condition
                      x_ae567c2fb75be05905677af440075565_4
                      (Prims.op_Addition
                       (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                       (BoxInt 1))
                      @x3)))
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                   (or
                    label_3
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                    (BoxBool_proj_0
                     (FStar.IntegerIntervals.interval_condition
                      x_ae567c2fb75be05905677af440075565_4
                      (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                      @x3))))
                  :qid @query.4))
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                (or
                 label_4
                 ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(43,26-43,30)
                  (Prims.precedes
                   U_zero
                   U_zero
                   Prims.int
                   Prims.int
                   (Prims.op_Subtraction
                    (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                    x_ae567c2fb75be05905677af440075565_4)
                   (Prims.op_Subtraction
                    x_64adf08d2b2db30b4ad332da089b0fde_5
                    x_ae567c2fb75be05905677af440075565_4))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Tm_arrow_e9917b874ab7aae626559f36385ad43c uu___319))
                    ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,40-54,44); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
                    (= x_33b08ded6004f8d2e87dc9b8b70e0050_6 @x3))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 x_8fe11045cad05e4db61334196a77eeea_1)
                       ;; def=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48); use=FStar.Algebra.CommMonoid.Fold.fst(42,4-43,48)
                       (=
                        (FStar.Algebra.CommMonoid.Fold.fold
                         uu___319
                         x_8fe11045cad05e4db61334196a77eeea_1
                         x_c35e9ea35c99c59727120fb70df3c065_2
                         x_7213e4d4b093247d7374e2458a8698cc_3
                         x_ae567c2fb75be05905677af440075565_4
                         (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                         x_33b08ded6004f8d2e87dc9b8b70e0050_6)
                        @x4)
                       ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(43,47-43,48)
                       (>
                        (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
                        (BoxInt_proj_0
                         (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1)))))
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(43,47-43,48)
                      (or
                       label_5
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(43,47-43,48)
                       (BoxBool_proj_0
                        (FStar.IntegerIntervals.interval_condition
                         x_ae567c2fb75be05905677af440075565_4
                         (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                         x_64adf08d2b2db30b4ad332da089b0fde_5))))
                     :qid @query.6)))
                  :qid @query.5))))
              :qid @query.3))))
          :qid @query.2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.Fold.fold (Universe Term Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented
 (Fuel Universe Term Term Term Term Term Term)
 Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
; projectee: cm a eq -> _: a -> _: a -> a
(declare-fun Tm_arrow_456e04671393f4983d978fcadc5ce3e4 (Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
  :named @fuel_correspondence_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_a04967d799bd64ae06244dbf0206b7de))
  :named @kick_partial_app_a04967d799bd64ae06244dbf0206b7de))
; kick_partial_app
;;; Fact-ids: Name FStar.Seq.Permutation.func_sum; Namespace FStar.Seq.Permutation
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
  :named @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
; interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; Equation for fuel-instrumented recursive function: FStar.Algebra.CommMonoid.Fold.fold
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3))
      (HasType @x5 Prims.int)
      (HasType @x6 (FStar.IntegerIntervals.not_less_than @x5))
      (HasType @x7 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x5 @x6 @x2 @u1)))
     (=
      (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 (Prims.op_Equality Prims.int @x6 @x5)))
       (ite
        (= @lb8 (BoxBool true))
        (ApplyTT @x7 @x6)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
            @x3)
           @x4)
          (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented
           @u0
           @u1
           @x2
           @x3
           @x4
           @x5
           (Prims.op_Subtraction @x6 (BoxInt 1))
           @x7))
         (ApplyTT @x7 @x6))))))
    :weight 0
    :pattern
     ((FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
  :named equation_with_fuel_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
        @x3)
       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3))
      (HasType @x5 Prims.int)
      (HasType @x6 (FStar.IntegerIntervals.not_less_than @x5))
      (HasType @x7 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x5 @x6 @x2 @u1)))
     (HasType
      (FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      @x2))
    :pattern
     ((FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
  :named token_correspondence_FStar.Algebra.CommMonoid.Fold.fold.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Fold.fold; Namespace FStar.Algebra.CommMonoid.Fold
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12); use=FStar.Algebra.CommMonoid.Fold.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 Prims.int)
      (HasType @x5 (FStar.IntegerIntervals.not_less_than @x4))
      (HasType @x6 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x4 @x5 @x1 @u0)))
     (HasType (FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Fold.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.CommMonoid.Fold.fold))
  :named typing_FStar.Algebra.CommMonoid.Fold.fold))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
(push) ;; push{1
; universe local constant
(declare-fun uu___756 () Universe)
; c : Type (Type)
(declare-fun x_01f0f46f0ce696e3020060af6244f261_1 () Term)
; binder_x_01f0f46f0ce696e3020060af6244f261_1
;;; Fact-ids: 
(assert
 (! (HasType x_01f0f46f0ce696e3020060af6244f261_1 (Tm_type uu___756))
  :named binder_x_01f0f46f0ce696e3020060af6244f261_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_1c4c7093bbbe53fe70ad3b59b21d5503_2 () Term)
; binder_x_1c4c7093bbbe53fe70ad3b59b21d5503_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1c4c7093bbbe53fe70ad3b59b21d5503_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___756 x_01f0f46f0ce696e3020060af6244f261_1))
  :named binder_x_1c4c7093bbbe53fe70ad3b59b21d5503_2))
; cm : FStar.Algebra.CommMonoid.Equiv.cm c eq (FStar.Algebra.CommMonoid.Equiv.cm c eq)
(declare-fun x_c817821c125b35c62e80090990b40d0b_3 () Term)
; binder_x_c817821c125b35c62e80090990b40d0b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c817821c125b35c62e80090990b40d0b_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___756
    x_01f0f46f0ce696e3020060af6244f261_1
    x_1c4c7093bbbe53fe70ad3b59b21d5503_2))
  :named binder_x_c817821c125b35c62e80090990b40d0b_3))
; a : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_4 () Term)
; binder_x_ae567c2fb75be05905677af440075565_4
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_4 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_4))
; b : FStar.IntegerIntervals.not_less_than a (FStar.IntegerIntervals.not_less_than a)
(declare-fun x_64adf08d2b2db30b4ad332da089b0fde_5 () Term)
; binder_x_64adf08d2b2db30b4ad332da089b0fde_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_64adf08d2b2db30b4ad332da089b0fde_5
   (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
  :named binder_x_64adf08d2b2db30b4ad332da089b0fde_5))
; expr1 : _: FStar.IntegerIntervals.ifrom_ito a b -> c (_: FStar.IntegerIntervals.ifrom_ito a b -> c)
(declare-fun x_37329ceaa76c1a747be7f672d21ab6de_6 () Term)
; _: ifrom_ito a b -> c
(declare-fun Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 (Universe) Term)
; kinding_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(45,23-47,31); use=FStar.Algebra.CommMonoid.Fold.fst(47,16-47,36)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
  :named kinding_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(45,23-47,31); use=FStar.Algebra.CommMonoid.Fold.fst(47,16-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
; interpretation_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(45,23-47,31); use=FStar.Algebra.CommMonoid.Fold.fst(47,16-47,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(45,23-47,31); use=FStar.Algebra.CommMonoid.Fold.fst(47,16-47,36)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5))
         (HasType (ApplyTT @x0 @x2) x_01f0f46f0ce696e3020060af6244f261_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544))
; binder_x_37329ceaa76c1a747be7f672d21ab6de_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_37329ceaa76c1a747be7f672d21ab6de_6
   (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 uu___756))
  :named binder_x_37329ceaa76c1a747be7f672d21ab6de_6))
; expr2 : _: FStar.IntegerIntervals.ifrom_ito a b -> c (_: FStar.IntegerIntervals.ifrom_ito a b -> c)
(declare-fun x_37329ceaa76c1a747be7f672d21ab6de_7 () Term)

; binder_x_37329ceaa76c1a747be7f672d21ab6de_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_37329ceaa76c1a747be7f672d21ab6de_7
   (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 uu___756))
  :named binder_x_37329ceaa76c1a747be7f672d21ab6de_7))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.Algebra.CommMonoid.Fold.fold_equality
 (Universe Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.Fold.fold_equality@tok (Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (i: FStar.IntegerIntervals.ifrom_ito a b). expr1 i == expr2 i) /\
;   (forall (pure_result: Prims.unit).
;       FStar.Algebra.CommMonoid.Fold.fold cm a b expr1 ==
;       FStar.Algebra.CommMonoid.Fold.fold cm a b expr2 ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (b > a == true ==>
;         b - 1 > a - 1 /\
;         (forall (return_val: FStar.IntegerIntervals.not_less_than a).
;             return_val == b - 1 ==>
;             (forall (t: Prims.int).
;                 FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                 FStar.IntegerIntervals.interval_condition a (b + 1) t) /\
;             (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                 expr1 == any_result ==>
;                 (forall (t: Prims.int).
;                     FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                     FStar.IntegerIntervals.interval_condition a (b + 1) t) /\ b - 1 - a << b - a /\
;                 (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                     expr2 == any_result ==>
;                     (forall (i: FStar.IntegerIntervals.ifrom_ito a (b - 1)). expr1 i == expr2 i) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr1 ==
;                         FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr2 ==>
;                         k pure_result))))) /\
;       (~(b > a = true) ==>
;         (forall (b: Prims.bool). b > a == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_equality’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(48,20-48,67); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
       (forall ((@x1 Term))
        (! (implies
          (HasType
           @x1
           (FStar.IntegerIntervals.ifrom_ito
            x_ae567c2fb75be05905677af440075565_4
            x_64adf08d2b2db30b4ad332da089b0fde_5))
          ;; def=FStar.Algebra.CommMonoid.Fold.fst(48,48-48,66); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
          (=
           (ApplyTT x_37329ceaa76c1a747be7f672d21ab6de_6 @x1)
           (ApplyTT x_37329ceaa76c1a747be7f672d21ab6de_7 @x1)))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Algebra.CommMonoid.Fold.fst(49,19-49,57); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (or
            label_2
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(49,19-49,57); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
            (=
             (FStar.Algebra.CommMonoid.Fold.fold
              uu___756
              x_01f0f46f0ce696e3020060af6244f261_1
              x_1c4c7093bbbe53fe70ad3b59b21d5503_2
              x_c817821c125b35c62e80090990b40d0b_3
              x_ae567c2fb75be05905677af440075565_4
              x_64adf08d2b2db30b4ad332da089b0fde_5
              x_37329ceaa76c1a747be7f672d21ab6de_6)
             (FStar.Algebra.CommMonoid.Fold.fold
              uu___756
              x_01f0f46f0ce696e3020060af6244f261_1
              x_1c4c7093bbbe53fe70ad3b59b21d5503_2
              x_c817821c125b35c62e80090990b40d0b_3
              x_ae567c2fb75be05905677af440075565_4
              x_64adf08d2b2db30b4ad332da089b0fde_5
              x_37329ceaa76c1a747be7f672d21ab6de_7))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
            (ApplyTT @x0 @x1)))
         :qid @query.2)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
         (and
          (implies
           ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,5-51,10); use=FStar.Algebra.CommMonoid.Fold.fst(51,5-51,10)
           (=
            (Prims.op_GreaterThan
             x_64adf08d2b2db30b4ad332da089b0fde_5
             x_ae567c2fb75be05905677af440075565_4)
            (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (and
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(51,35-51,42)
            (or
             label_3
             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(51,35-51,42)
             (>
              (BoxInt_proj_0 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1)))
              (BoxInt_proj_0 (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1)))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                (= @x2 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
               (and
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,43-51,48); use=FStar.Algebra.CommMonoid.Fold.fst(51,43-51,48)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.int)
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,43-51,48)
                    (BoxBool_proj_0
                     (FStar.IntegerIntervals.interval_condition
                      x_ae567c2fb75be05905677af440075565_4
                      (Prims.op_Addition
                       (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                       (BoxInt 1))
                      @x3)))
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,43-51,48)
                   (or
                    label_4
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,43-51,48)
                    (BoxBool_proj_0
                     (FStar.IntegerIntervals.interval_condition
                      x_ae567c2fb75be05905677af440075565_4
                      (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                      @x3))))
                  :qid @query.6))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 uu___756))
                    ;; def=FStar.Algebra.CommMonoid.Fold.fsti(60,19-60,24); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                    (= x_37329ceaa76c1a747be7f672d21ab6de_6 @x3))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                   (and
                    ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.int)
                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                        (BoxBool_proj_0
                         (FStar.IntegerIntervals.interval_condition
                          x_ae567c2fb75be05905677af440075565_4
                          (Prims.op_Addition
                           (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                           (BoxInt 1))
                          @x4)))
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                       (or
                        label_5
                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                        (BoxBool_proj_0
                         (FStar.IntegerIntervals.interval_condition
                          x_ae567c2fb75be05905677af440075565_4
                          (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                          @x4))))
                      :qid @query.8))
                    ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                    (or
                     label_6
                     ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                     (Valid
                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,49-51,54)
                      (Prims.precedes
                       U_zero
                       U_zero
                       Prims.int
                       Prims.int
                       (Prims.op_Subtraction
                        (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                        x_ae567c2fb75be05905677af440075565_4)
                       (Prims.op_Subtraction
                        x_64adf08d2b2db30b4ad332da089b0fde_5
                        x_ae567c2fb75be05905677af440075565_4))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Tm_arrow_9f56f192a9d7e9b41afc96452b4b5544 uu___756))
                        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(60,25-60,30); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                        (= x_37329ceaa76c1a747be7f672d21ab6de_7 @x4))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                       (and
                        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(61,20-61,67); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                        (forall ((@x5 Term))
                         (! (implies
                           (HasType
                            @x5
                            (FStar.IntegerIntervals.ifrom_ito
                             x_ae567c2fb75be05905677af440075565_4
                             (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))))
                           ;; def=FStar.Algebra.CommMonoid.Fold.fsti(61,48-61,66); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                           (or
                            label_7
                            ;; def=FStar.Algebra.CommMonoid.Fold.fsti(61,48-61,66); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                            (=
                             (ApplyTT x_37329ceaa76c1a747be7f672d21ab6de_6 @x5)
                             (ApplyTT x_37329ceaa76c1a747be7f672d21ab6de_7 @x5))))
                          :qid @query.10))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.unit)
                            ;; def=FStar.Algebra.CommMonoid.Fold.fsti(62,19-62,57); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                            (=
                             (FStar.Algebra.CommMonoid.Fold.fold
                              uu___756
                              x_01f0f46f0ce696e3020060af6244f261_1
                              x_1c4c7093bbbe53fe70ad3b59b21d5503_2
                              x_c817821c125b35c62e80090990b40d0b_3
                              x_ae567c2fb75be05905677af440075565_4
                              (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                              x_37329ceaa76c1a747be7f672d21ab6de_6)
                             (FStar.Algebra.CommMonoid.Fold.fold
                              uu___756
                              x_01f0f46f0ce696e3020060af6244f261_1
                              x_1c4c7093bbbe53fe70ad3b59b21d5503_2
                              x_c817821c125b35c62e80090990b40d0b_3
                              x_ae567c2fb75be05905677af440075565_4
                              (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                              x_37329ceaa76c1a747be7f672d21ab6de_7)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(51,16-51,29)
                            (ApplyTT @x1 @x5)))
                          :qid @query.11))))
                      :qid @query.9))))
                  :qid @query.7))))
              :qid @query.5))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (not
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,5-51,10); use=FStar.Algebra.CommMonoid.Fold.fst(51,5-51,10)
            (=
             (Prims.op_GreaterThan
              x_64adf08d2b2db30b4ad332da089b0fde_5
              x_ae567c2fb75be05905677af440075565_4)
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
               (=
                (Prims.op_GreaterThan
                 x_64adf08d2b2db30b4ad332da089b0fde_5
                 x_ae567c2fb75be05905677af440075565_4)
                @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(51,2-51,54)
                  (ApplyTT @x1 @x3)))
                :qid @query.13)))
             :qid @query.12)))))
        :qid @query.3)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_equality, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___81 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: ifrom_ito a a -> c
(declare-fun Tm_arrow_e000f3239f24198f799f09f8e58996ec (Term Term Universe) Term)
; kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(64,27-65,53); use=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,58)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(64,27-65,53); use=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
; interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(64,27-65,53); use=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(64,27-65,53); use=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,58)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.ifrom_ito @x1 @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(66,4-66,38); use=FStar.Algebra.CommMonoid.Fold.fsti(66,4-66,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (a: Prims.int)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a a -> c))
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   a > a - 1 /\
;   (forall (any_result: Prims.int).
;       a == any_result ==>
;       (forall (any_result: c).
;           FStar.Algebra.CommMonoid.Fold.fold cm a a expr == any_result ==>
;           FStar.IntegerIntervals.interval_condition a (a + 1) a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Algebra.CommMonoid.Fold.fold_singleton_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(64,0-66,38); use=FStar.Algebra.CommMonoid.Fold.fsti(64,0-66,38)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___81))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___81 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___81 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x3 @x0 uu___81))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(66,10-66,38)
      (and
       ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(66,21-66,22)
       (or
        label_1
        ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(66,21-66,22)
        (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(66,10-66,38)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.int)
           ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,19-65,27); use=FStar.Algebra.CommMonoid.Fold.fsti(66,10-66,38)
           (= @x3 @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(66,10-66,38)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fsti(66,10-66,38)
              (= (FStar.Algebra.CommMonoid.Fold.fold uu___81 @x0 @x1 @x2 @x3 @x3 @x4) @x7))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(66,36-66,37)
             (or
              label_2
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(66,36-66,37)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition @x3 (Prims.op_Addition @x3 (BoxInt 1)) @x3))))
            :qid @query.2)))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_singleton_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___81 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: ifrom_ito a a -> c
(declare-fun Tm_arrow_e000f3239f24198f799f09f8e58996ec (Term Term Universe) Term)
; kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,53); use=FStar.Algebra.CommMonoid.Fold.fst(53,4-53,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named kinding_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,53); use=FStar.Algebra.CommMonoid.Fold.fst(53,4-53,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
; interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,53); use=FStar.Algebra.CommMonoid.Fold.fst(53,4-53,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(65,40-65,53); use=FStar.Algebra.CommMonoid.Fold.fst(53,4-53,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.ifrom_ito @x1 @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_e000f3239f24198f799f09f8e58996ec))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(54,4-54,45); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (a: Prims.int)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a a -> c)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       a > a - 1 /\
;       (forall (any_result: Prims.int).
;           a == any_result ==>
;           (forall (any_result: c).
;               FStar.Algebra.CommMonoid.Fold.fold cm a a expr == any_result ==>
;               FStar.IntegerIntervals.interval_condition a (a + 1) a))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Algebra.CommMonoid.Fold.fold cm a a expr == expr a ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fold_singleton_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___81))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___81 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___81 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (Tm_arrow_e000f3239f24198f799f09f8e58996ec @x3 @x0 uu___81)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
          (and
           ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(54,28-54,29)
           (or
            label_1
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
            (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.int)
               ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,19-54,20); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
               (= @x3 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 @x0)
                  ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
                  (= (FStar.Algebra.CommMonoid.Fold.fold uu___81 @x0 @x1 @x2 @x3 @x3 @x4) @x7))
                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(54,43-54,44)
                 (or
                  label_2
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
                  (BoxBool_proj_0
                   (FStar.IntegerIntervals.interval_condition
                    @x3
                    (Prims.op_Addition @x3 (BoxInt 1))
                    @x3))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_3 (HasType @x6 Prims.unit))
               ;; def=FStar.Algebra.CommMonoid.Fold.fst(54,10-54,45); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
               (or
                label_4
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(54,10-54,45); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
                (=
                 (FStar.Algebra.CommMonoid.Fold.fold uu___81 @x0 @x1 @x2 @x3 @x3 @x4)
                 (ApplyTT @x4 @x3))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(54,48-54,50)
                (ApplyTT @x5 @x6)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x5 @x6)))
            :qid @query.6)))
         :qid @query.4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_singleton_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___138 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(76,4-76,71); use=FStar.Algebra.CommMonoid.Fold.fsti(76,4-76,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))

; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (a: Prims.int)
;   (b: FStar.IntegerIntervals.greater_than a)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a b -> c))
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (b > a ==> b > a - 1) /\
;   (forall (any_result: FStar.IntegerIntervals.greater_than a).
;       b == any_result ==>
;       (forall (any_result: c).
;           FStar.Algebra.CommMonoid.Fold.fold cm a b expr == any_result ==>
;           b - 1 > a - 1 /\
;           (forall (return_val: FStar.IntegerIntervals.not_less_than a).
;               return_val == b - 1 ==>
;               (forall (t: Prims.int).
;                   FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                   FStar.IntegerIntervals.interval_condition a (b + 1) t) /\
;               (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                   expr == any_result ==>
;                   (forall (any_result: c).
;                       FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr == any_result ==>
;                       b > a ==> FStar.IntegerIntervals.interval_condition a (b + 1) b)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Algebra.CommMonoid.Fold.fold_snoc_decomposition’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(72,0-76,71); use=FStar.Algebra.CommMonoid.Fold.fsti(72,0-76,71)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___138))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___138 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___138 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.greater_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___138))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
      (and
       (implies
        ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,21-76,22)
        (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x3))
        ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,21-76,22)
        (or
         label_1
         ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,21-76,22)
         (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1))))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (FStar.IntegerIntervals.greater_than @x3))
           ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,19-74,39); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
           (= @x4 @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
              (= (FStar.Algebra.CommMonoid.Fold.fold uu___138 @x0 @x1 @x2 @x3 @x4 @x5) @x8))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
             (and
              ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,41-76,46)
              (or
               label_2
               ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,41-76,46)
               (>
                (BoxInt_proj_0 (Prims.op_Subtraction @x4 (BoxInt 1)))
                (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (FStar.IntegerIntervals.not_less_than @x3))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                  (= @x9 (Prims.op_Subtraction @x4 (BoxInt 1))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                 (and
                  ;; def=FStar.Algebra.CommMonoid.Fold.fsti(76,47-76,51); use=FStar.Algebra.CommMonoid.Fold.fsti(76,47-76,51)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 Prims.int)
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(76,47-76,51)
                      (BoxBool_proj_0
                       (FStar.IntegerIntervals.interval_condition
                        @x3
                        (Prims.op_Addition (Prims.op_Subtraction @x4 (BoxInt 1)) (BoxInt 1))
                        @x10)))
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(76,47-76,51)
                     (or
                      label_3
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(76,47-76,51)
                      (BoxBool_proj_0
                       (FStar.IntegerIntervals.interval_condition
                        @x3
                        (Prims.op_Addition @x4 (BoxInt 1))
                        @x10))))
                    :qid @query.4))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___138))
                      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,40-75,33); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                      (= @x5 @x10))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 @x0)
                         ;; def=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71); use=FStar.Algebra.CommMonoid.Fold.fsti(76,10-76,71)
                         (=
                          (FStar.Algebra.CommMonoid.Fold.fold
                           uu___138
                           @x0
                           @x1
                           @x2
                           @x3
                           (Prims.op_Subtraction @x4 (BoxInt 1))
                           @x5)
                          @x11)
                         ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(76,68-76,69)
                         (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x3)))
                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(76,68-76,69)
                        (or
                         label_4
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(76,68-76,69)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           @x3
                           (Prims.op_Addition @x4 (BoxInt 1))
                           @x4))))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_snoc_decomposition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___138 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,4-57,71); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_4af2d9329f70c2c78a005bb618c3028b))
  :named @kick_partial_app_4af2d9329f70c2c78a005bb618c3028b))
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (a: Prims.int)
;   (b: FStar.IntegerIntervals.greater_than a)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (b > a ==> b > a - 1) /\
;       (forall (any_result: FStar.IntegerIntervals.greater_than a).
;           b == any_result ==>
;           (forall (any_result: c).
;               FStar.Algebra.CommMonoid.Fold.fold cm a b expr == any_result ==>
;               b - 1 > a - 1 /\
;               (forall (return_val: FStar.IntegerIntervals.not_less_than a).
;                   return_val == b - 1 ==>
;                   (forall (t: Prims.int).
;                       FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                       FStar.IntegerIntervals.interval_condition a (b + 1) t) /\
;                   (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                       expr == any_result ==>
;                       (forall (any_result: c).
;                           FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr == any_result ==>
;                           b > a ==> FStar.IntegerIntervals.interval_condition a (b + 1) b)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Algebra.CommMonoid.Fold.fold cm a b expr ==
;           cm.mult (FStar.Algebra.CommMonoid.Fold.fold cm a (b - 1) expr) (expr b) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fold_snoc_decomposition’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___138))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___138 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___138 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.greater_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___138)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
          (and
           (implies
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
            (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x3))
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,21-57,22)
            (or
             label_1
             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
             (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1))))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (FStar.IntegerIntervals.greater_than @x3))
               ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,19-54,20); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
               (= @x4 @x7))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 @x0)
                  ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                  (= (FStar.Algebra.CommMonoid.Fold.fold uu___138 @x0 @x1 @x2 @x3 @x4 @x5) @x8))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                 (and
                  ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,41-57,46)
                  (or
                   label_2
                   ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                   (>
                    (BoxInt_proj_0 (Prims.op_Subtraction @x4 (BoxInt 1)))
                    (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.IntegerIntervals.not_less_than @x3))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                      (= @x9 (Prims.op_Subtraction @x4 (BoxInt 1))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                     (and
                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,47-57,51); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Prims.int)
                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                          (BoxBool_proj_0
                           (FStar.IntegerIntervals.interval_condition
                            @x3
                            (Prims.op_Addition (Prims.op_Subtraction @x4 (BoxInt 1)) (BoxInt 1))
                            @x10)))
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(57,47-57,51)
                         (or
                          label_3
                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                          (BoxBool_proj_0
                           (FStar.IntegerIntervals.interval_condition
                            @x3
                            (Prims.op_Addition @x4 (BoxInt 1))
                            @x10))))
                        :qid @query.5))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType
                           @x10
                           (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___138))
                          ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,40-54,44); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                          (= @x5 @x10))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 @x0)
                             ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,10-57,71); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                             (=
                              (FStar.Algebra.CommMonoid.Fold.fold
                               uu___138
                               @x0
                               @x1
                               @x2
                               @x3
                               (Prims.op_Subtraction @x4 (BoxInt 1))
                               @x5)
                              @x11)
                             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                             (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x3)))
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(57,68-57,69)
                            (or
                             label_4
                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                             (BoxBool_proj_0
                              (FStar.IntegerIntervals.interval_condition
                               @x3
                               (Prims.op_Addition @x4 (BoxInt 1))
                               @x4))))
                           :qid @query.7)))
                        :qid @query.6))))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_5 (HasType @x7 Prims.unit))
               ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,10-57,71); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
               (or
                label_6
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(57,10-57,71); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                (=
                 (FStar.Algebra.CommMonoid.Fold.fold uu___138 @x0 @x1 @x2 @x3 @x4 @x5)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___138)
                      @x0)
                     @x1)
                    @x2)
                   (FStar.Algebra.CommMonoid.Fold.fold
                    uu___138
                    @x0
                    @x1
                    @x2
                    @x3
                    (Prims.op_Subtraction @x4 (BoxInt 1))
                    @x5))
                  (ApplyTT @x5 @x4)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(57,74-57,76)
                (ApplyTT @x6 @x7)))
             :qid @query.9)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x7 Term))
           (! (implies
             (HasType @x7 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x6 @x7)))
            :qid @query.10)))
         :qid @query.8))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_snoc_decomposition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IntegerIntervals.closed_interval_size (Term Term) Term)
(declare-fun
 FStar.Seq.Permutation.init_func_from_expr
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun FStar.Seq.Permutation.init_func_from_expr@tok (Universe) Term)
; expr: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c) ->     a: FStar.IntegerIntervals.ifrom_ito n0 nk ->     b: FStar.IntegerIntervals.ifrom_ito a nk ->     i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size a b)   -> c
(declare-fun Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 (Universe) Term)
; interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 @u1))
     (and
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.int)
          (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
          (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x2 @u1))
          (HasType @x6 (FStar.IntegerIntervals.ifrom_ito @x3 @x4))
          (HasType @x7 (FStar.IntegerIntervals.ifrom_ito @x6 @x4))
          (HasType
           @x8
           (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x6 @x7))))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8)
          @x2))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.2))
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.int))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.3))
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.int)
          (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.4))
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.int)
          (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
          (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.5))
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.int)
          (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
          (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x2 @u1))
          (HasType @x6 (FStar.IntegerIntervals.ifrom_ito @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.6))
      ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.int)
          (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
          (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x2 @u1))
          (HasType @x6 (FStar.IntegerIntervals.ifrom_ito @x3 @x4))
          (HasType @x7 (FStar.IntegerIntervals.ifrom_ito @x6 @x4)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 @u1)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19))
; Equation for FStar.IntegerIntervals.closed_interval_size
;;; Fact-ids: Name FStar.IntegerIntervals.closed_interval_size; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(61,4-61,24); use=FStar.IntegerIntervals.fst(61,4-61,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.closed_interval_size @x0 @x1)
     (FStar.IntegerIntervals.interval_size
      @x0
      (Prims.op_Addition @x1 (BoxInt 1))
      (FStar.IntegerIntervals.ifrom_ito @x0 @x1)))
    :pattern ((FStar.IntegerIntervals.closed_interval_size @x0 @x1))
    :qid equation_FStar.IntegerIntervals.closed_interval_size))
  :named equation_FStar.IntegerIntervals.closed_interval_size))
; Equation for FStar.Seq.Permutation.init_func_from_expr
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,4-113,23); use=FStar.Seq.Permutation.fsti(113,4-113,23)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT @x4 (Prims.op_Addition @x2 @x7)))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Seq.Permutation.init_func_from_expr))
  :named equation_FStar.Seq.Permutation.init_func_from_expr))
; function token typing
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,4-113,23); use=FStar.Seq.Permutation.fsti(113,4-113,23)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Seq.Permutation.init_func_from_expr@tok @u0)
     (Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 @u0))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr@tok @u0))
    :qid function_token_typing_FStar.Seq.Permutation.init_func_from_expr))
  :named function_token_typing_FStar.Seq.Permutation.init_func_from_expr))
; kinding_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,25-117,60); use=FStar.Seq.Permutation.fsti(113,25-118,5)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19))
  :named kinding_Tm_arrow_6e6293fcaa660ae3631b0ed5ea3eee19))
; Name-token correspondence
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,4-113,23); use=FStar.Seq.Permutation.fsti(113,4-113,23)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Seq.Permutation.fsti(113,4-113,23); use=FStar.Seq.Permutation.fsti(113,4-113,23)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok @u0) @x1) @x2)
            @x3)
           @x4)
          @x5)
         @x6)
        @x7)
       (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok @u0) @x1) @x2)
             @x3)
            @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.Seq.Permutation.init_func_from_expr.1))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr@tok @u0))
    :qid token_correspondence_FStar.Seq.Permutation.init_func_from_expr))
  :named token_correspondence_FStar.Seq.Permutation.init_func_from_expr))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.closed_interval_size; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(61,4-61,24); use=FStar.IntegerIntervals.fst(61,4-61,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (FStar.IntegerIntervals.closed_interval_size @x0 @x1) Prims.nat))
    :pattern ((FStar.IntegerIntervals.closed_interval_size @x0 @x1))
    :qid typing_FStar.IntegerIntervals.closed_interval_size))
  :named typing_FStar.IntegerIntervals.closed_interval_size))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.init_func_from_expr; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(113,4-113,23); use=FStar.Seq.Permutation.fsti(113,4-113,23)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.int)
      (HasType @x3 (FStar.IntegerIntervals.not_less_than @x2))
      (HasType @x4 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x2 @x3 @x1 @u0))
      (HasType @x5 (FStar.IntegerIntervals.ifrom_ito @x2 @x3))
      (HasType @x6 (FStar.IntegerIntervals.ifrom_ito @x5 @x3))
      (HasType
       @x7
       (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x5 @x6))))
     (HasType (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7) @x1))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Seq.Permutation.init_func_from_expr))
  :named typing_FStar.Seq.Permutation.init_func_from_expr))
(push) ;; push{1
; universe local constant
(declare-fun uu___144 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(85,4-87,71); use=FStar.Algebra.CommMonoid.Fold.fsti(85,4-85,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; i: under (closed_interval_size a b) -> c
(declare-fun Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 (Term Term Term Universe) Term)
; kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fsti(84,52-87,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fsti(84,52-87,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fsti(84,52-87,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fsti(84,52-87,70)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok @u0) @x1) @x2)
          @x3)
         @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_c47f0bc823529a10b2085a12eac7148c))
  :named @kick_partial_app_c47f0bc823529a10b2085a12eac7148c))
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (a: Prims.int)
;   (b: FStar.IntegerIntervals.not_less_than a)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a b -> c))
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.IntegerIntervals.interval_condition a (b + 1) a /\
;   (forall (any_result: Prims.int).
;       a == any_result ==>
;       (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;       (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;           b == any_result ==>
;           (forall (any_result:
;               (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size a b)
;                   -> c)).
;               FStar.Seq.Permutation.init_func_from_expr expr a b == any_result ==>
;               (forall (i: Prims.int).
;                   i >= 0 /\ i < FStar.IntegerIntervals.closed_interval_size a b ==>
;                   FStar.IntegerIntervals.interval_condition 0
;                     (FStar.IntegerIntervals.closed_interval_size a b)
;                     i))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(80,0-87,71); use=FStar.Algebra.CommMonoid.Fold.fsti(80,0-87,71)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___144))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___144 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___144 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___144))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
      (and
       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,65-87,66)
       (or
        label_1
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,65-87,66)
        (BoxBool_proj_0
         (FStar.IntegerIntervals.interval_condition @x3 (Prims.op_Addition @x4 (BoxInt 1)) @x3)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.int)
           ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
           (= @x3 @x7))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
          (and
           (implies
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(87,67-87,68)
            (> (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1))))
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,67-87,68)
            (or
             label_2
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,67-87,68)
             (BoxBool_proj_0
              (FStar.IntegerIntervals.interval_condition @x3 (Prims.op_Addition @x4 (BoxInt 1)) @x4))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (FStar.IntegerIntervals.not_less_than @x3))
               ;; def=FStar.Seq.Permutation.fsti(116,25-116,26); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
               (= @x4 @x8))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x3 @x4 @x0 uu___144))
                  ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fsti(86,34-87,69)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok uu___144) @x0)
                        @x3)
                       @x4)
                      @x5)
                     @x3)
                    @x4)
                   @x9))
                 ;; def=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69); use=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 Prims.int)
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69)
                     (>= (BoxInt_proj_0 @x10) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69)
                     (<
                      (BoxInt_proj_0 @x10)
                      (BoxInt_proj_0 (FStar.IntegerIntervals.closed_interval_size @x3 @x4))))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69)
                    (or
                     label_3
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,39-87,69)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       (BoxInt 0)
                       (FStar.IntegerIntervals.closed_interval_size @x3 @x4)
                       @x10))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit (Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Mktuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_b (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.init (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.foldm_snoc (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.foldr_snoc (Universe Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Seq.Properties.foldr_snoc.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term)
 Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_074099188c180d8cce8e7f9a880a4b74 (Term Term Universe Universe) Term)
; i: Prims.nat{i < len} -> a
(declare-fun Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 (Term Term Universe) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple2
    (FStar.Pervasives.Native.Mktuple2_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_2 __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x1 @x2 @u3))
     (and
      ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x1 @x2 @u3)))
    :qid FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
; Assumption: FStar.Pervasives.Native.tuple2__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple2))
  :named data_elim_FStar.Pervasives.Native.Mktuple2))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for FStar.Seq.Permutation.foldm_snoc
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Properties.foldr_snoc
      @u0
      @u0
      @x1
      @x1
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      @x4
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Seq.Permutation.foldm_snoc))
  :named equation_FStar.Seq.Permutation.foldm_snoc))
; Equation for FStar.Seq.Properties.snoc
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 @x2 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x3)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.snoc))
  :named equation_FStar.Seq.Properties.snoc))
; Equation for FStar.Seq.Properties.split
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x3)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (FStar.Seq.Base.length @u0 @x1 @x2))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.split))
  :named equation_FStar.Seq.Properties.split))
; Equation for FStar.Seq.Properties.un_snoc
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.Seq.Properties.split
          @u0
          @x1
          @x2
          (Prims.op_Subtraction (FStar.Seq.Base.length @u0 @x1 @x2) (BoxInt 1)))))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.Seq.Base.index @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (BoxInt 0)))))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.un_snoc))
  :named equation_FStar.Seq.Properties.un_snoc))
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.foldr_snoc
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (=
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u2 @x4 @x6) (BoxInt 0))))
       (ite
        (= @lb8 (BoxBool true))
        @x7
        (let ((@lb9 (FStar.Seq.Properties.un_snoc @u2 @x4 @x6)))
         (ApplyTT
          (ApplyTT @x5 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
          (FStar.Seq.Properties.foldr_snoc.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           @x5
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
           @x7)))))))
    :weight 0
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Pervasives.Native.Mktuple2 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple2_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple2_@1 @x1))
      (= @x4 (FStar.Pervasives.Native.Mktuple2_@_a @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple2_@_b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_5d9696350a157477e21b91be2606dfff
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1))))
    :qid haseqTm_refine_5d9696350a157477e21b91be2606dfff))
  :named haseqTm_refine_5d9696350a157477e21b91be2606dfff))
; haseq for Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2))))
    :qid haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; haseq for Tm_refine_9a97b1e6b8592dc7d674835070a48bbc
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; haseq for Tm_refine_b372a24d89856fd2323cc7a66e574377
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x2) @x2))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2))))
    :qid haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
  :named haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.1))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.2)))
  :named kinding_FStar.Pervasives.Native.tuple2@tok))
; kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
; Lemma: FStar.Seq.Base.init_index_
;;; Fact-ids: Name FStar.Seq.Base.init_index_; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0))
      (HasType @x4 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(218,20-218,27); use=FStar.Seq.Base.fsti(218,20-218,27)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x2)))
     ;; def=FStar.Seq.Base.fsti(219,13-219,56); use=FStar.Seq.Base.fsti(219,13-219,56)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3) @x4) (ApplyTT @x3 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.init_index_))
  :named lemma_FStar.Seq.Base.init_index_))
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
; Lemma: FStar.Seq.Base.lemma_eq_elim
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_elim; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
      (Valid
       ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
       (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Seq.Base.fsti(189,14-189,22)
     (= @x2 @x3))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_elim))
  :named lemma_FStar.Seq.Base.lemma_eq_elim))
; Lemma: FStar.Seq.Base.lemma_eq_intro
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_intro; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.Seq.Base.fsti(177,16-177,37)
      (= (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.Seq.Base.fsti(178,18-178,114)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
         ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.Seq.Base.fsti(178,87-178,113)
         (= (FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4)))
        :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
        :qid lemma_FStar.Seq.Base.lemma_eq_intro.1)))
     ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_intro))
  :named lemma_FStar.Seq.Base.lemma_eq_intro))
; Lemma: FStar.Seq.Base.lemma_eq_refl
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_refl; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(183,15-183,25); use=FStar.Seq.Base.fsti(183,15-183,25)
      (= @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_refl))
  :named lemma_FStar.Seq.Base.lemma_eq_refl))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_init_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_init_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0)))
     ;; def=FStar.Seq.Base.fsti(99,11-99,41); use=FStar.Seq.Base.fsti(99,11-99,41)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_init_len))
  :named lemma_FStar.Seq.Base.lemma_init_len))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; Lemma: FStar.Seq.Properties.snoc_slice_index
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(588,11-588,64); use=FStar.Seq.Properties.fsti(588,11-588,64)
     (=
      (FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (Prims.op_Addition @x4 (BoxInt 1)))))
    :pattern
     ((FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :qid lemma_FStar.Seq.Properties.snoc_slice_index))
  :named lemma_FStar.Seq.Properties.snoc_slice_index))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@0 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@1 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_1
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_2
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_a
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_b
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Properties.fsti(365,31-365,44)
      (not (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Properties.fsti(56,38-56,44)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Properties.fsti(56,48-56,61)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(585,11-585,17); use=FStar.Seq.Properties.fsti(585,11-585,17)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(585,21-585,33); use=FStar.Seq.Properties.fsti(585,21-585,33)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Properties.fsti(365,68-365,93)
      (=
       @x3
       (FStar.Seq.Properties.snoc
        @u2
        @x4
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple2))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple2))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.Native.tuple2@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple2@tok))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (HasType
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      @x3))
    :pattern ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.equal; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(166,4-166,9); use=FStar.Seq.Base.fsti(166,4-166,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.equal))
  :named typing_FStar.Seq.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.init; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,26-39,30); use=FStar.Seq.Base.fsti(39,26-39,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0)))
     (HasType (FStar.Seq.Base.init @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.init @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.init))
  :named typing_FStar.Seq.Base.init))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.foldm_snoc))
  :named typing_FStar.Seq.Permutation.foldm_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x2 @u1 @u0))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x3))
      (HasType @x6 @x2))
     (HasType (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Seq.Properties.foldr_snoc))
  :named typing_FStar.Seq.Properties.foldr_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.snoc))
  :named typing_FStar.Seq.Properties.snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.split))
  :named typing_FStar.Seq.Properties.split))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (HasType
      (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
      (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x2 @x1)))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.un_snoc))
  :named typing_FStar.Seq.Properties.un_snoc))
(push) ;; push{1
; universe local constant
(declare-fun uu___1500 () Universe)
; c : Type (Type)
(declare-fun x_bb2ec2be5f6148221e99f472ffb4f704_1 () Term)
; binder_x_bb2ec2be5f6148221e99f472ffb4f704_1
;;; Fact-ids: 
(assert
 (! (HasType x_bb2ec2be5f6148221e99f472ffb4f704_1 (Tm_type uu___1500))
  :named binder_x_bb2ec2be5f6148221e99f472ffb4f704_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_223d3463f00c034a8ae93fc752d40929_2 () Term)
; binder_x_223d3463f00c034a8ae93fc752d40929_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_223d3463f00c034a8ae93fc752d40929_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___1500 x_bb2ec2be5f6148221e99f472ffb4f704_1))
  :named binder_x_223d3463f00c034a8ae93fc752d40929_2))
; cm : FStar.Algebra.CommMonoid.Equiv.cm c eq (FStar.Algebra.CommMonoid.Equiv.cm c eq)
(declare-fun x_889b9b0385e965713c4279e3fdcc301d_3 () Term)
; binder_x_889b9b0385e965713c4279e3fdcc301d_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_889b9b0385e965713c4279e3fdcc301d_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___1500
    x_bb2ec2be5f6148221e99f472ffb4f704_1
    x_223d3463f00c034a8ae93fc752d40929_2))
  :named binder_x_889b9b0385e965713c4279e3fdcc301d_3))
; a : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_4 () Term)
; binder_x_ae567c2fb75be05905677af440075565_4
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_4 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_4))
; b : FStar.IntegerIntervals.not_less_than a (FStar.IntegerIntervals.not_less_than a)
(declare-fun x_64adf08d2b2db30b4ad332da089b0fde_5 () Term)
; binder_x_64adf08d2b2db30b4ad332da089b0fde_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_64adf08d2b2db30b4ad332da089b0fde_5
   (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
  :named binder_x_64adf08d2b2db30b4ad332da089b0fde_5))
; expr : _: FStar.IntegerIntervals.ifrom_ito a b -> c (_: FStar.IntegerIntervals.ifrom_ito a b -> c)
(declare-fun x_d5b247f19e63bf99931ed13ab9f0bb24_6 () Term)
; _: ifrom_ito a b -> c
(declare-fun Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e (Universe) Term)
; kinding_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-63,51); use=FStar.Algebra.CommMonoid.Fold.fst(63,36-63,56)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
  :named kinding_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-63,51); use=FStar.Algebra.CommMonoid.Fold.fst(63,36-63,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
; interpretation_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-63,51); use=FStar.Algebra.CommMonoid.Fold.fst(63,36-63,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-63,51); use=FStar.Algebra.CommMonoid.Fold.fst(63,36-63,56)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5))
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e))
; binder_x_d5b247f19e63bf99931ed13ab9f0bb24_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_d5b247f19e63bf99931ed13ab9f0bb24_6
   (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e uu___1500))
  :named binder_x_d5b247f19e63bf99931ed13ab9f0bb24_6))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm
 (Universe Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm@tok (Universe) Term)
(declare-fun label_40 () Bool)
(declare-fun label_39 () Bool)
(declare-fun label_38 () Bool)
(declare-fun label_37 () Bool)
(declare-fun label_36 () Bool)
(declare-fun label_35 () Bool)
(declare-fun label_34 () Bool)
(declare-fun label_33 () Bool)
(declare-fun label_32 () Bool)
(declare-fun label_31 () Bool)
(declare-fun label_30 () Bool)
(declare-fun label_29 () Bool)
(declare-fun label_28 () Bool)
(declare-fun label_27 () Bool)
(declare-fun label_26 () Bool)
(declare-fun label_25 () Bool)
(declare-fun label_24 () Bool)
(declare-fun label_23 () Bool)
(declare-fun label_22 () Bool)
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(64,4-67,25); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; i: under (closed_interval_size a b) -> c
(declare-fun Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 (Universe) Term)
; kinding_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,31-92,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
  :named kinding_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,31-92,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
; interpretation_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,31-92,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u1))
     (and
      ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,31-92,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.under
           (FStar.IntegerIntervals.closed_interval_size
            x_ae567c2fb75be05905677af440075565_4
            x_64adf08d2b2db30b4ad332da089b0fde_5)))
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6cad913dda10212aa8274ec0676a1ec3))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok @u0) @x1) @x2)
          @x3)
         @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_c31349c3e02fc7c0ecc6e8c52d69d3e0))
  :named @kick_partial_app_c31349c3e02fc7c0ecc6e8c52d69d3e0))

(declare-fun Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(69,13-69,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(69,13-69,17)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.IntegerIntervals.closed_interval_size
         x_ae567c2fb75be05905677af440075565_4
         x_64adf08d2b2db30b4ad332da089b0fde_5)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
    :qid refinement_interpretation_Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
  :named refinement_interpretation_Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
; haseq for Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_52faba732a2dd727d9c7ffd1ac5b283b))
; i: nat{i < closed_interval_size a b} -> c
(declare-fun Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 (Universe) Term)
; kinding_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-69,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
  :named kinding_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-69,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
; interpretation_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-69,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u1))
     (and
      ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-69,17)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_52faba732a2dd727d9c7ffd1ac5b283b)
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_9ec66ed1957ec8728d0ebace2c707358))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_1d5d3ac6f8a0f173331044def07ecf41))
  :named @kick_partial_app_1d5d3ac6f8a0f173331044def07ecf41))












(declare-fun Tm_refine_0558aec95819f41538d6290a1688dcd4 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_0558aec95819f41538d6290a1688dcd4 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0558aec95819f41538d6290a1688dcd4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(78,18-78,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0558aec95819f41538d6290a1688dcd4)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(78,18-78,22)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Subtraction
         (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
         x_ae567c2fb75be05905677af440075565_4)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0558aec95819f41538d6290a1688dcd4))
    :qid refinement_interpretation_Tm_refine_0558aec95819f41538d6290a1688dcd4))
  :named refinement_interpretation_Tm_refine_0558aec95819f41538d6290a1688dcd4))
; haseq for Tm_refine_0558aec95819f41538d6290a1688dcd4
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0558aec95819f41538d6290a1688dcd4))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_0558aec95819f41538d6290a1688dcd4))
; i: nat{i < b + 1 - a} -> c
(declare-fun Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed (Universe) Term)
; kinding_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-78,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
  :named kinding_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-78,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
; interpretation_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-78,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u1))
     (and
      ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-78,22)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_0558aec95819f41538d6290a1688dcd4)
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed))
; i: under (closed_interval_size a (b - 1)) -> c
(declare-fun Tm_arrow_166f919198625510fa87e4f575ae3e5e (Universe) Term)
; kinding_Tm_arrow_166f919198625510fa87e4f575ae3e5e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
  :named kinding_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
; interpretation_Tm_arrow_166f919198625510fa87e4f575ae3e5e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u1))
     (and
      ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.under
           (FStar.IntegerIntervals.closed_interval_size
            x_ae567c2fb75be05905677af440075565_4
            (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1)))))
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_166f919198625510fa87e4f575ae3e5e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_166f919198625510fa87e4f575ae3e5e @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_166f919198625510fa87e4f575ae3e5e))
(declare-fun Tm_refine_ab56f5ef13a94da150b81f6bf6347085 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ab56f5ef13a94da150b81f6bf6347085 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ab56f5ef13a94da150b81f6bf6347085))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(80,17-80,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ab56f5ef13a94da150b81f6bf6347085)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(80,17-80,21)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Subtraction
         x_64adf08d2b2db30b4ad332da089b0fde_5
         x_ae567c2fb75be05905677af440075565_4)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ab56f5ef13a94da150b81f6bf6347085))
    :qid refinement_interpretation_Tm_refine_ab56f5ef13a94da150b81f6bf6347085))
  :named refinement_interpretation_Tm_refine_ab56f5ef13a94da150b81f6bf6347085))
; haseq for Tm_refine_ab56f5ef13a94da150b81f6bf6347085
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ab56f5ef13a94da150b81f6bf6347085))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_ab56f5ef13a94da150b81f6bf6347085))
; i: nat{i < b - a} -> c
(declare-fun Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 (Universe) Term)
; kinding_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-80,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))
  :named kinding_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-80,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))
; interpretation_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-80,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u1))
     (and
      ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-80,21)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_ab56f5ef13a94da150b81f6bf6347085)
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63))

; _: c -> _: c -> c
(declare-fun Tm_arrow_402d91cee88d909a27457eb27a27d48b (Universe) Term)
; kinding_Tm_arrow_402d91cee88d909a27457eb27a27d48b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-60,32); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-60,49)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
  :named kinding_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-60,32); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-60,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
; interpretation_Tm_arrow_402d91cee88d909a27457eb27a27d48b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-60,32); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-60,49)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-60,32); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-60,49)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_bb2ec2be5f6148221e99f472ffb4f704_1)
          (HasType @x3 x_bb2ec2be5f6148221e99f472ffb4f704_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_402d91cee88d909a27457eb27a27d48b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-60,32); use=FStar.Algebra.CommMonoid.Fold.fst(60,48-60,49)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_bb2ec2be5f6148221e99f472ffb4f704_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_402d91cee88d909a27457eb27a27d48b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_402d91cee88d909a27457eb27a27d48b @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_402d91cee88d909a27457eb27a27d48b))
; _: ifrom_ito a (b - 1) -> c
(declare-fun Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 (Universe) Term)
; kinding_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-77,35); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))
  :named kinding_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-77,35); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))
; interpretation_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-77,35); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,31-77,35); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_4
           (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))))
         (HasType (ApplyTT @x0 @x2) x_bb2ec2be5f6148221e99f472ffb4f704_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93))


(declare-fun Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u0 @x1) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u0 @x1) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))
  :named refinement_kinding_Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_bb2ec2be5f6148221e99f472ffb4f704_1)
        x_bb2ec2be5f6148221e99f472ffb4f704_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
      (=
       @x3
       (FStar.Seq.Properties.snoc
        @u2
        x_bb2ec2be5f6148221e99f472ffb4f704_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_bb2ec2be5f6148221e99f472ffb4f704_1)
         x_bb2ec2be5f6148221e99f472ffb4f704_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_bb2ec2be5f6148221e99f472ffb4f704_1)
         x_bb2ec2be5f6148221e99f472ffb4f704_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))
  :named refinement_interpretation_Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))
; haseq for Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_bb2ec2be5f6148221e99f472ffb4f704_1)
        x_bb2ec2be5f6148221e99f472ffb4f704_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962 @u0 @x1))))
    :qid haseqTm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))
  :named haseqTm_refine_d40a0ec61bfb56fac73f40c8f5dc8962))






; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_df2309fd85245c2f87d1c53b03b55722))
  :named @kick_partial_app_df2309fd85245c2f87d1c53b03b55722))



















; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     FStar.IntegerIntervals.interval_condition a (b + 1) a /\
;     (forall (any_result: Prims.int).
;         a == any_result ==>
;         (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;         (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;             b == any_result ==>
;             (forall (any_result:
;                 (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size a b)
;                     -> c)).
;                 FStar.Seq.Permutation.init_func_from_expr expr a b == any_result ==>
;                 (forall (i: Prims.int).
;                     i >= 0 /\ i < FStar.IntegerIntervals.closed_interval_size a b ==>
;                     FStar.IntegerIntervals.interval_condition 0
;                       (FStar.IntegerIntervals.closed_interval_size a b)
;                       i))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Algebra.CommMonoid.Fold.fold cm a b expr)
;           (FStar.Seq.Permutation.foldm_snoc cm
;               (FStar.Seq.Base.init (FStar.IntegerIntervals.closed_interval_size a b)
;                   (FStar.Seq.Permutation.init_func_from_expr expr a b))) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (b = a == true ==>
;           FStar.IntegerIntervals.interval_condition a (b + 1) a /\
;           (forall (any_result: Prims.int).
;               a == any_result ==>
;               (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;               (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;                   b == any_result ==>
;                   (forall (any_result:
;                       (
;                             i:
;                               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size
;                                     a
;                                     b)
;                           -> c)).
;                       FStar.Seq.Permutation.init_func_from_expr expr a b == any_result ==>
;                       (forall (i: Prims.int).
;                           i >= 0 /\ i < FStar.IntegerIntervals.closed_interval_size a b ==>
;                           FStar.IntegerIntervals.interval_condition 0
;                             (FStar.IntegerIntervals.closed_interval_size a b)
;                             i) /\
;                       (forall (return_val:
;                           (i: Prims.nat{i < FStar.IntegerIntervals.closed_interval_size a b} -> c)).
;                           return_val == FStar.Seq.Permutation.init_func_from_expr expr a b ==>
;                           FStar.Seq.Permutation.init_func_from_expr expr a b == return_val ==>
;                           (forall (any_result: FStar.Seq.Base.seq c).
;                               FStar.Seq.Base.init (FStar.IntegerIntervals.closed_interval_size a b)
;                                 (FStar.Seq.Permutation.init_func_from_expr expr a b) ==
;                               any_result ==>
;                               (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;                               (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;                                   b == any_result ==>
;                                   (forall (any_result: c).
;                                       expr b == any_result ==>
;                                       (forall (any_result: FStar.Seq.Base.seq c).
;                                           FStar.Seq.Base.create 1 (expr b) == any_result ==>
;                                           FStar.Seq.Base.equal (FStar.Seq.Base.create 1 (expr b))
;                                             any_result /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.Seq.Base.create 1 (expr b) == any_result ==>
;                                               (b > a - 1 ==>
;                                                 FStar.IntegerIntervals.interval_condition a
;                                                   (b + 1)
;                                                   b) /\
;                                               (forall (any_result:
;                                                   FStar.IntegerIntervals.not_less_than a).
;                                                   b == any_result ==>
;                                                   (forall (any_result: c).
;                                                       expr b == any_result ==>
;                                                       (forall (pure_result: Prims.unit).
;                                                           eq.eq (FStar.Seq.Permutation.foldm_snoc cm
;                                                                 (FStar.Seq.Base.create 1 (expr b)))
;                                                             (expr b) ==>
;                                                           (b > a - 1 ==>
;                                                             FStar.IntegerIntervals.interval_condition
;                                                               a
;                                                               (b + 1)
;                                                               b) /\
;                                                           (forall (any_result:
;                                                               FStar.IntegerIntervals.not_less_than a)
;                                                             .
;                                                               b == any_result ==>
;                                                               (forall (any_result: c).
;                                                                   expr b == any_result ==>
;                                                                   eq.eq (FStar.Seq.Permutation.foldm_snoc
;                                                                         cm
;                                                                         any_result)
;                                                                     (expr b) /\
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       eq.eq (expr b)
;                                                                         (FStar.Seq.Permutation.foldm_snoc
;                                                                             cm
;                                                                             any_result) ==>
;                                                                       (b > a - 1 ==>
;                                                                         FStar.IntegerIntervals.interval_condition
;                                                                           a
;                                                                           (b + 1)
;                                                                           b) /\
;                                                                       (forall (any_result:
;                                                                           FStar.IntegerIntervals.not_less_than
;                                                                             a).
;                                                                           b == any_result ==>
;                                                                           (forall (any_result: c).
;                                                                               expr b == any_result ==>
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   eq.eq (expr b)
;                                                                                     (expr b) ==>
;                                                                                   (b > a - 1 ==>
;                                                                                     FStar.IntegerIntervals.interval_condition
;                                                                                       a
;                                                                                       (b + 1)
;                                                                                       b) /\
;                                                                                   (forall (any_result:
;                                                                                       FStar.IntegerIntervals.not_less_than
;                                                                                         a).
;                                                                                       b ==
;                                                                                       any_result ==>
;                                                                                       (forall (any_result:
;                                                                                           c).
;                                                                                           expr b ==
;                                                                                           any_result ==>
;                                                                                           eq.eq (FStar.Algebra.CommMonoid.Fold.fold
;                                                                                                 cm
;                                                                                                 a
;                                                                                                 b
;                                                                                                 expr
;                                                                                             )
;                                                                                             (expr b) /\
;                                                                                           eq.eq (expr
;                                                                                                 b)
;                                                                                             (FStar.Seq.Permutation.foldm_snoc
;                                                                                                 cm
;                                                                                                 any_result
;                                                                                               ) /\
;                                                                                           (forall (pure_result:
;                                                                                               Prims.unit)
;                                                                                             .
;                                                                                               eq.eq (
;                                                                                                   FStar.Algebra.CommMonoid.Fold.fold
;                                                                                                     cm
;                                                                                                     a
;                                                                                                     b
;                                                                                                     expr
;                                                                                                   )
;                                                                                                 (FStar.Seq.Permutation.foldm_snoc
;                                                                                                     cm
;                                                                                                     any_result
;                                                                                                   ) ==>
;                                                                                               k pure_result
;                                                                                               ))))))
;                                                                   )))))))))))))))) /\
;         (~(b = a = true) ==>
;           (forall (b: Prims.bool).
;               b = a == b ==>
;               (forall (b: c).
;                   FStar.Algebra.CommMonoid.Fold.fold cm a b expr == b ==>
;                   (forall (t: Prims.int).
;                       FStar.IntegerIntervals.interval_condition a (b - 1 + 1) t ==>
;                       FStar.IntegerIntervals.interval_condition a (b + 1) t) /\
;                   (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito a b -> c)).
;                       expr == any_result ==>
;                       b + 1 - a >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == b + 1 - a ==>
;                           FStar.IntegerIntervals.interval_condition a (b + 1) a /\
;                           (forall (any_result: Prims.int).
;                               a == any_result ==>
;                               (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;                               (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;                                   b == any_result ==>
;                                   (forall (any_result:
;                                       (
;                                             i:
;                                               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size
;                                                     a
;                                                     b)
;                                           -> c)).
;                                       FStar.Seq.Permutation.init_func_from_expr expr a b ==
;                                       any_result ==>
;                                       (forall (i: Prims.int).
;                                           i >= 0 /\ i < b + 1 - a ==>
;                                           FStar.IntegerIntervals.interval_condition 0
;                                             (FStar.IntegerIntervals.closed_interval_size a b)
;                                             i) /\
;                                       (forall (return_val: (i: Prims.nat{i < b + 1 - a} -> c)).
;                                           return_val ==
;                                           FStar.Seq.Permutation.init_func_from_expr expr a b ==>
;                                           FStar.Seq.Permutation.init_func_from_expr expr a b ==
;                                           return_val ==>
;                                           (forall (any_result: FStar.Seq.Base.seq c).
;                                               FStar.Seq.Base.init (b + 1 - a)
;                                                 (FStar.Seq.Permutation.init_func_from_expr expr a b) ==
;                                               any_result ==>
;                                               (forall (b: c).
;                                                   FStar.Seq.Permutation.foldm_snoc cm any_result ==
;                                                   b ==>
;                                                   b - a >= 0 /\
;                                                   (forall (return_val: Prims.nat).
;                                                       return_val == b - a ==>
;                                                       b - 1 > a - 1 /\
;                                                       (forall (return_val:
;                                                           FStar.IntegerIntervals.not_less_than a).
;                                                           return_val == b - 1 ==>
;                                                           FStar.IntegerIntervals.interval_condition a
;                                                             (b - 1 + 1)
;                                                             a /\
;                                                           (forall (any_result: Prims.int).
;                                                               a == any_result ==>
;                                                               FStar.IntegerIntervals.interval_condition
;                                                                 a
;                                                                 (b - 1 + 1)
;                                                                 (b - 1) /\
;                                                               (forall (return_val:
;                                                                   FStar.IntegerIntervals.ifrom_ito a
;                                                                     (b - 1)).
;                                                                   return_val == b - 1 ==>
;                                                                   (forall (any_result:
;                                                                       (
;                                                                             i:
;                                                                               FStar.IntegerIntervals.under
;                                                                                 (FStar.IntegerIntervals.closed_interval_size
;                                                                                     a
;                                                                                     (b - 1))
;                                                                           -> c)).
;                                                                       FStar.Seq.Permutation.init_func_from_expr
;                                                                         any_result
;                                                                         a
;                                                                         (b - 1) ==
;                                                                       any_result ==>
;                                                                       (forall (i: Prims.int).
;                                                                           i >= 0 /\ i < b - a ==>
;                                                                           FStar.IntegerIntervals.interval_condition
;                                                                             0
;                                                                             (FStar.IntegerIntervals.closed_interval_size
;                                                                                 a
;                                                                                 (b - 1))
;                                                                             i) /\
;                                                                       (forall (return_val:
;                                                                           (i: Prims.nat{i < b - a}
;                                                                               -> c)).
;                                                                           return_val ==
;                                                                           FStar.Seq.Permutation.init_func_from_expr
;                                                                             any_result
;                                                                             a
;                                                                             (b - 1) ==>
;                                                                           FStar.Seq.Permutation.init_func_from_expr
;                                                                             any_result
;                                                                             a
;                                                                             (b - 1) ==
;                                                                           return_val ==>
;                                                                           (forall (any_result:
;                                                                               FStar.Seq.Base.seq c).
;                                                                               FStar.Seq.Base.init (b -
;                                                                                   a)
;                                                                                 (FStar.Seq.Permutation.init_func_from_expr
;                                                                                     any_result
;                                                                                     a
;                                                                                     (b - 1)) ==
;                                                                               any_result ==>
;                                                                               b - 1 > a - 1 /\
;                                                                               (forall (return_val:
;                                                                                   FStar.IntegerIntervals.not_less_than
;                                                                                     a).
;                                                                                   return_val ==
;                                                                                   b - 1 ==>
;                                                                                   (forall (t:
;                                                                                       Prims.int).
;                                                                                       FStar.IntegerIntervals.interval_condition
;                                                                                         a
;                                                                                         (b - 1 + 1)
;                                                                                         t ==>
;                                                                                       FStar.IntegerIntervals.interval_condition
;                                                                                         a
;                                                                                         (b + 1)
;                                                                                         t) /\
;                                                                                   (forall (any_result:
;                                                                                       (
;                                                                                             _:
;                                                                                               FStar.IntegerIntervals.ifrom_ito
;                                                                                                 a
;                                                                                                 b
;                                                                                           -> c)).
;                                                                                       expr ==
;                                                                                       any_result ==>
;                                                                                       (forall (any_result:
;                                                                                           c).
;                                                                                           FStar.Algebra.CommMonoid.Fold.fold
;                                                                                             cm
;                                                                                             a
;                                                                                             (b - 1)
;                                                                                             expr ==
;                                                                                           any_result ==>
;                                                                                           (forall (b:
;                                                                                               c).
;                                                                                               FStar.Seq.Permutation.foldm_snoc
;                                                                                                 cm
;                                                                                                 any_result
;                                                                                                ==
;                                                                                               b ==>
;                                                                                               (b >
;                                                                                                 a -
;                                                                                                 1 ==>
;                                                                                                 FStar.IntegerIntervals.interval_condition
;                                                                                                   a
;                                                                                                   (b +
;                                                                                                     1
;                                                                                                   )
;                                                                                                   b) /\
;                                                                                               (forall
;                                                                                                   (any_result:
;                                                                                                   FStar.IntegerIntervals.not_less_than
;                                                                                                     a
;                                                                                                   ).
;                                                                                                   b ==
;                                                                                                   any_result ==>
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       c)
;                                                                                                     .
;                                                                                                       expr
;                                                                                                         b
;                                                                                                        ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (b:
;                                                                                                           (
; 
;                                                                                                                 _:
;                                                                                                                   c ->
;                                                                                                                 _:
;                                                                                                                   c
;                                                                                                               -> c
;                                                                                                           ))
;                                                                                                         .
;                                                                                                           cm
;                                                                                                             .mult ==
;                                                                                                           b ==>
;                                                                                                           b -
;                                                                                                           1 >
;                                                                                                           a -
;                                                                                                           1 /\
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (return_val:
;                                                                                                               FStar.IntegerIntervals.not_less_than
;                                                                                                                 a
;                                                                                                               )
;                                                                                                             .
;                                                                                                               return_val ==
;                                                                                                               b -
;                                                                                                               1 ==>
;                                                                                                               b -
;                                                                                                               1 -
;                                                                                                               a <<
;                                                                                                               b -
;                                                                                                               a /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (any_result:
;                                                                                                                   (
; 
;                                                                                                                         _:
;                                                                                                                           FStar.IntegerIntervals.ifrom_ito
;                                                                                                                             a
;                                                                                                                             (
;                                                                                                                               b -
;                                                                                                                               1
;                                                                                                                             )
; 
;                                                                                                                       -> c
;                                                                                                                   ))
;                                                                                                                 .
;                                                                                                                   any_result ==
;                                                                                                                   any_result ==>
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (pure_result:
;                                                                                                                       Prims.unit)
;                                                                                                                     .
;                                                                                                                       eq
;                                                                                                                         .eq
;                                                                                                                         (
;                                                                                                                           FStar.Algebra.CommMonoid.Fold.fold
;                                                                                                                             cm
;                                                                                                                             a
;                                                                                                                             (
;                                                                                                                               b -
;                                                                                                                               1
;                                                                                                                             )
;                                                                                                                             any_result
; 
;                                                                                                                         )
;                                                                                                                         (
;                                                                                                                           FStar.Seq.Permutation.foldm_snoc
;                                                                                                                             cm
;                                                                                                                             (
;                                                                                                                               FStar.Seq.Base.init
;                                                                                                                                 (
;                                                                                                                                   FStar.IntegerIntervals.closed_interval_size
;                                                                                                                                     a
;                                                                                                                                     (
;                                                                                                                                       b -
;                                                                                                                                       1
;                                                                                                                                     )
; 
;                                                                                                                                 )
;                                                                                                                                 (
;                                                                                                                                   FStar.Seq.Permutation.init_func_from_expr
;                                                                                                                                     any_result
;                                                                                                                                     a
;                                                                                                                                     (
;                                                                                                                                       b -
;                                                                                                                                       1
;                                                                                                                                     )
; 
;                                                                                                                                 )
; 
;                                                                                                                             )
; 
;                                                                                                                         )
;                                                                                                                        ==>
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (pure_result:
;                                                                                                                           Prims.unit)
;                                                                                                                         .
;                                                                                                                           eq
;                                                                                                                             .eq
;                                                                                                                             (
;                                                                                                                               cm
;                                                                                                                                 .mult
;                                                                                                                                 any_result
;                                                                                                                                 b
; 
;                                                                                                                             )
;                                                                                                                             (
;                                                                                                                               cm
;                                                                                                                                 .mult
;                                                                                                                                 b
;                                                                                                                                 any_result
; 
;                                                                                                                             )
;                                                                                                                            ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (pure_result:
;                                                                                                                               Prims.unit)
;                                                                                                                             .
;                                                                                                                               eq
;                                                                                                                                 .eq
;                                                                                                                                 any_result
;                                                                                                                                 any_result
;                                                                                                                                ==>
;                                                                                                                               eq
;                                                                                                                                 .eq
;                                                                                                                                 any_result
;                                                                                                                                 b
;                                                                                                                                /\
;                                                                                                                               eq
;                                                                                                                                 .eq
;                                                                                                                                 any_result
;                                                                                                                                 any_result
;                                                                                                                                /\
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (pure_result:
;                                                                                                                                   Prims.unit)
;                                                                                                                                 .
;                                                                                                                                   eq
;                                                                                                                                     .eq
;                                                                                                                                     (
;                                                                                                                                       cm
;                                                                                                                                         .mult
;                                                                                                                                         any_result
;                                                                                                                                         any_result
; 
;                                                                                                                                     )
;                                                                                                                                     (
;                                                                                                                                       cm
;                                                                                                                                         .mult
;                                                                                                                                         b
;                                                                                                                                         any_result
; 
;                                                                                                                                     )
;                                                                                                                                    ==>
;                                                                                                                                   FStar.Seq.Base.length
;                                                                                                                                     any_result
;                                                                                                                                    >
;                                                                                                                                   0 /\
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (any_result:
;                                                                                                                                       FStar.Seq.Base.seq
;                                                                                                                                         c
;                                                                                                                                       )
;                                                                                                                                     .
;                                                                                                                                       any_result ==
;                                                                                                                                       any_result ==>
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (pure_result:
;                                                                                                                                           Prims.unit)
;                                                                                                                                         .
;                                                                                                                                           FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                             cm
;                                                                                                                                             any_result
;                                                                                                                                            ==
;                                                                                                                                           cm
;                                                                                                                                             .mult
;                                                                                                                                             (
;                                                                                                                                               FStar.Pervasives.Native.snd
;                                                                                                                                                 (
;                                                                                                                                                   FStar.Seq.Properties.un_snoc
;                                                                                                                                                     any_result
; 
;                                                                                                                                                 )
; 
;                                                                                                                                             )
;                                                                                                                                             (
;                                                                                                                                               FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                 cm
;                                                                                                                                                 (
;                                                                                                                                                   FStar.Pervasives.Native.fst
;                                                                                                                                                     (
;                                                                                                                                                       FStar.Seq.Properties.un_snoc
;                                                                                                                                                         any_result
; 
;                                                                                                                                                     )
; 
;                                                                                                                                                 )
; 
;                                                                                                                                             )
;                                                                                                                                            ==>
;                                                                                                                                           FStar.Seq.Base.length
;                                                                                                                                             any_result
;                                                                                                                                            <>
;                                                                                                                                           0 /\
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (any_result:
;                                                                                                                                               FStar.Seq.Base.seq
;                                                                                                                                                 c
;                                                                                                                                               )
;                                                                                                                                             .
;                                                                                                                                               any_result ==
;                                                                                                                                               any_result ==>
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (any_result:
;                                                                                                                                                   r:
;                                                                                                                                                   (
;                                                                                                                                                     FStar.Seq.Base.seq
;                                                                                                                                                       c
;                                                                                                                                                      &
;                                                                                                                                                     c
;                                                                                                                                                   )
;                                                                                                                                                     {
;                                                                                                                                                       any_result ==
;                                                                                                                                                       FStar.Seq.Properties.snoc
;                                                                                                                                                         (
;                                                                                                                                                           FStar.Pervasives.Native.fst
;                                                                                                                                                             r
; 
;                                                                                                                                                         )
;                                                                                                                                                         (
;                                                                                                                                                           FStar.Pervasives.Native.snd
;                                                                                                                                                             r
; 
;                                                                                                                                                         )
; 
;                                                                                                                                                     })
;                                                                                                                                                 .
;                                                                                                                                                   FStar.Seq.Properties.un_snoc
;                                                                                                                                                     any_result
;                                                                                                                                                    ==
;                                                                                                                                                   any_result ==>
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (return_val:
;                                                                                                                                                       r:
;                                                                                                                                                       (
;                                                                                                                                                         FStar.Seq.Base.seq
;                                                                                                                                                           c
;                                                                                                                                                          &
;                                                                                                                                                         c
;                                                                                                                                                       )
;                                                                                                                                                         {
;                                                                                                                                                           any_result ==
;                                                                                                                                                           FStar.Seq.Properties.snoc
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Pervasives.Native.fst
;                                                                                                                                                                 r
; 
;                                                                                                                                                             )
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Pervasives.Native.snd
;                                                                                                                                                                 r
; 
;                                                                                                                                                             )
; 
;                                                                                                                                                         })
;                                                                                                                                                     .
;                                                                                                                                                       return_val ==
;                                                                                                                                                       FStar.Seq.Properties.un_snoc
;                                                                                                                                                         any_result
;                                                                                                                                                        ==>
;                                                                                                                                                       FStar.Seq.Properties.un_snoc
;                                                                                                                                                         any_result
;                                                                                                                                                        ==
;                                                                                                                                                       return_val ==>
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (any_result:
;                                                                                                                                                           FStar.Seq.Base.seq
;                                                                                                                                                             c
;                                                                                                                                                           )
;                                                                                                                                                         .
;                                                                                                                                                           FStar.Pervasives.Native.fst
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Seq.Properties.un_snoc
;                                                                                                                                                                 any_result
; 
;                                                                                                                                                             )
;                                                                                                                                                            ==
;                                                                                                                                                           any_result ==>
;                                                                                                                                                           FStar.Seq.Base.equal
;                                                                                                                                                             any_result
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Pervasives.Native.fst
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.Seq.Properties.un_snoc
;                                                                                                                                                                     any_result
; 
;                                                                                                                                                                 )
; 
;                                                                                                                                                             )
;                                                                                                                                                            /\
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (pure_result:
;                                                                                                                                                               Prims.unit)
;                                                                                                                                                             .
;                                                                                                                                                               any_result ==
;                                                                                                                                                               FStar.Pervasives.Native.fst
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.Seq.Properties.un_snoc
;                                                                                                                                                                     any_result
; 
;                                                                                                                                                                 )
;                                                                                                                                                                ==>
;                                                                                                                                                               eq
;                                                                                                                                                                 .eq
;                                                                                                                                                                 b
;                                                                                                                                                                 (
;                                                                                                                                                                   b
;                                                                                                                                                                     b
;                                                                                                                                                                     any_result
; 
;                                                                                                                                                                 )
;                                                                                                                                                                /\
;                                                                                                                                                               (
;                                                                                                                                                                 forall
;                                                                                                                                                                   (pure_result:
;                                                                                                                                                                   Prims.unit)
;                                                                                                                                                                 .
;                                                                                                                                                                   eq
;                                                                                                                                                                     .eq
;                                                                                                                                                                     (
;                                                                                                                                                                       b
;                                                                                                                                                                         b
;                                                                                                                                                                         any_result
; 
;                                                                                                                                                                     )
;                                                                                                                                                                     b
;                                                                                                                                                                    ==>
;                                                                                                                                                                   eq
;                                                                                                                                                                     .eq
;                                                                                                                                                                     b
;                                                                                                                                                                     (
;                                                                                                                                                                       b
;                                                                                                                                                                         b
;                                                                                                                                                                         any_result
; 
;                                                                                                                                                                     )
;                                                                                                                                                                    /\
;                                                                                                                                                                   eq
;                                                                                                                                                                     .eq
;                                                                                                                                                                     (
;                                                                                                                                                                       b
;                                                                                                                                                                         b
;                                                                                                                                                                         any_result
; 
;                                                                                                                                                                     )
;                                                                                                                                                                     b
;                                                                                                                                                                    /\
;                                                                                                                                                                   (
;                                                                                                                                                                     forall
;                                                                                                                                                                       (pure_result:
;                                                                                                                                                                       Prims.unit)
;                                                                                                                                                                     .
;                                                                                                                                                                       eq
;                                                                                                                                                                         .eq
;                                                                                                                                                                         b
;                                                                                                                                                                         b
;                                                                                                                                                                        ==>
;                                                                                                                                                                       k
;                                                                                                                                                                         pure_result
; 
;                                                                                                                                                                   )
;                                                                                                                                                               )
;                                                                                                                                                           )
;                                                                                                                                                       )
;                                                                                                                                                   )
;                                                                                                                                               )
;                                                                                                                                           )
;                                                                                                                                       )
;                                                                                                                                   )
;                                                                                                                               )
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               )
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   ))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_equals_seq_foldm’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
       (and
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(61,30-61,31)
        (or
         label_1
         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
         (BoxBool_proj_0
          (FStar.IntegerIntervals.interval_condition
           x_ae567c2fb75be05905677af440075565_4
           (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
           x_ae567c2fb75be05905677af440075565_4)))
        ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.int)
            ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (= x_ae567c2fb75be05905677af440075565_4 @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
           (and
            (implies
             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
             (>
              (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
              (BoxInt_proj_0 (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1))))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(62,30-62,31)
             (or
              label_2
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                x_ae567c2fb75be05905677af440075565_4
                (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                x_64adf08d2b2db30b4ad332da089b0fde_5))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
                ;; def=FStar.Seq.Permutation.fsti(116,25-116,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                (= x_64adf08d2b2db30b4ad332da089b0fde_5 @x2))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 uu___1500))
                   ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                          x_bb2ec2be5f6148221e99f472ffb4f704_1)
                         x_ae567c2fb75be05905677af440075565_4)
                        x_64adf08d2b2db30b4ad332da089b0fde_5)
                       x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                      x_ae567c2fb75be05905677af440075565_4)
                     x_64adf08d2b2db30b4ad332da089b0fde_5)
                    @x3))
                  ;; def=FStar.Algebra.CommMonoid.Fold.fst(66,39-66,69); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.int)
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                      (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0
                        (FStar.IntegerIntervals.closed_interval_size
                         x_ae567c2fb75be05905677af440075565_4
                         x_64adf08d2b2db30b4ad332da089b0fde_5))))
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(66,39-66,69)
                     (or
                      label_3
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                      (BoxBool_proj_0
                       (FStar.IntegerIntervals.interval_condition
                        (BoxInt 0)
                        (FStar.IntegerIntervals.closed_interval_size
                         x_ae567c2fb75be05905677af440075565_4
                         x_64adf08d2b2db30b4ad332da089b0fde_5)
                        @x4))))
                    :qid @query.4)))
                 :qid @query.3)))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_4 (HasType @x1 Prims.unit))
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(64,19-66,70); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (or
             label_5
             ;; def=FStar.Algebra.CommMonoid.Fold.fst(64,19-66,70); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Fold.fst(64,19-66,70); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1500)
                  x_bb2ec2be5f6148221e99f472ffb4f704_1)
                 x_223d3463f00c034a8ae93fc752d40929_2)
                (FStar.Algebra.CommMonoid.Fold.fold
                 uu___1500
                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                 x_223d3463f00c034a8ae93fc752d40929_2
                 x_889b9b0385e965713c4279e3fdcc301d_3
                 x_ae567c2fb75be05905677af440075565_4
                 x_64adf08d2b2db30b4ad332da089b0fde_5
                 x_d5b247f19e63bf99931ed13ab9f0bb24_6))
               (FStar.Seq.Permutation.foldm_snoc
                uu___1500
                x_bb2ec2be5f6148221e99f472ffb4f704_1
                x_223d3463f00c034a8ae93fc752d40929_2
                x_889b9b0385e965713c4279e3fdcc301d_3
                (FStar.Seq.Base.init
                 uu___1500
                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                 (FStar.IntegerIntervals.closed_interval_size
                  x_ae567c2fb75be05905677af440075565_4
                  x_64adf08d2b2db30b4ad332da089b0fde_5)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                       x_bb2ec2be5f6148221e99f472ffb4f704_1)
                      x_ae567c2fb75be05905677af440075565_4)
                     x_64adf08d2b2db30b4ad332da089b0fde_5)
                    x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                   x_ae567c2fb75be05905677af440075565_4)
                  x_64adf08d2b2db30b4ad332da089b0fde_5)))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
             (ApplyTT @x0 @x1)))
          :qid @query.6)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.8)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
          (and
           (implies
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,5-68,10); use=FStar.Algebra.CommMonoid.Fold.fst(68,5-68,10)
            (=
             (Prims.op_Equality
              Prims.int
              x_64adf08d2b2db30b4ad332da089b0fde_5
              x_ae567c2fb75be05905677af440075565_4)
             (BoxBool true))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (and
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,71-69,72)
             (or
              label_6
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,71-69,72)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                x_ae567c2fb75be05905677af440075565_4
                (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                x_ae567c2fb75be05905677af440075565_4)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 Prims.int)
                 ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                 (= x_ae567c2fb75be05905677af440075565_4 @x2))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                (and
                 (implies
                  ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(69,73-69,74)
                  (>
                   (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
                   (BoxInt_proj_0
                    (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1))))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,73-69,74)
                  (or
                   label_7
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,73-69,74)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     x_ae567c2fb75be05905677af440075565_4
                     (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                     x_64adf08d2b2db30b4ad332da089b0fde_5))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                 (forall ((@x3 Term))
                  (! (implies
                    (and
                     (HasType
                      @x3
                      (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
                     ;; def=FStar.Seq.Permutation.fsti(116,25-116,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                     (= x_64adf08d2b2db30b4ad332da089b0fde_5 @x3))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 uu___1500))
                        ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(69,13-69,75)
                        (=
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                               x_bb2ec2be5f6148221e99f472ffb4f704_1)
                              x_ae567c2fb75be05905677af440075565_4)
                             x_64adf08d2b2db30b4ad332da089b0fde_5)
                            x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                           x_ae567c2fb75be05905677af440075565_4)
                          x_64adf08d2b2db30b4ad332da089b0fde_5)
                         @x4))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                       (and
                        ;; def=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75); use=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.int)
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75)
                            (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
                            ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75)
                            (<
                             (BoxInt_proj_0 @x5)
                             (BoxInt_proj_0
                              (FStar.IntegerIntervals.closed_interval_size
                               x_ae567c2fb75be05905677af440075565_4
                               x_64adf08d2b2db30b4ad332da089b0fde_5))))
                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75)
                           (or
                            label_8
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(69,45-69,75)
                            (BoxBool_proj_0
                             (FStar.IntegerIntervals.interval_condition
                              (BoxInt 0)
                              (FStar.IntegerIntervals.closed_interval_size
                               x_ae567c2fb75be05905677af440075565_4
                               x_64adf08d2b2db30b4ad332da089b0fde_5)
                              @x5))))
                          :qid @query.12))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_arrow_9ec66ed1957ec8728d0ebace2c707358 uu___1500))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                            (=
                             @x5
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                                   x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                  x_ae567c2fb75be05905677af440075565_4)
                                 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                               x_ae567c2fb75be05905677af440075565_4)
                              x_64adf08d2b2db30b4ad332da089b0fde_5))
                            ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                            (=
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                                   x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                  x_ae567c2fb75be05905677af440075565_4)
                                 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                               x_ae567c2fb75be05905677af440075565_4)
                              x_64adf08d2b2db30b4ad332da089b0fde_5)
                             @x5))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType
                                @x6
                                (FStar.Seq.Base.seq uu___1500 x_bb2ec2be5f6148221e99f472ffb4f704_1))
                               ;; def=FStar.Algebra.CommMonoid.Fold.fst(69,8-69,75); use=FStar.Algebra.CommMonoid.Fold.fst(69,8-69,75)
                               (=
                                (FStar.Seq.Base.init
                                 uu___1500
                                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                                 (FStar.IntegerIntervals.closed_interval_size
                                  x_ae567c2fb75be05905677af440075565_4
                                  x_64adf08d2b2db30b4ad332da089b0fde_5)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500)
                                       x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                      x_ae567c2fb75be05905677af440075565_4)
                                     x_64adf08d2b2db30b4ad332da089b0fde_5)
                                    x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                   x_ae567c2fb75be05905677af440075565_4)
                                  x_64adf08d2b2db30b4ad332da089b0fde_5))
                                @x6))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                              (and
                               (implies
                                ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(70,34-70,35)
                                (>
                                 (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                 (BoxInt_proj_0
                                  (Prims.op_Subtraction
                                   x_ae567c2fb75be05905677af440075565_4
                                   (BoxInt 1))))
                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(70,34-70,35)
                                (or
                                 label_9
                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(70,34-70,35)
                                 (BoxBool_proj_0
                                  (FStar.IntegerIntervals.interval_condition
                                   x_ae567c2fb75be05905677af440075565_4
                                   (Prims.op_Addition
                                    x_64adf08d2b2db30b4ad332da089b0fde_5
                                    (BoxInt 1))
                                   x_64adf08d2b2db30b4ad332da089b0fde_5))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (FStar.IntegerIntervals.not_less_than
                                     x_ae567c2fb75be05905677af440075565_4))
                                   ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                   (= x_64adf08d2b2db30b4ad332da089b0fde_5 @x7))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                      (=
                                       (ApplyTT
                                        x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                        x_64adf08d2b2db30b4ad332da089b0fde_5)
                                       @x8))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x9
                                          (FStar.Seq.Base.seq
                                           uu___1500
                                           x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                         ;; def=FStar.Seq.Base.fsti(187,30-187,32); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                         (=
                                          (FStar.Seq.Base.create
                                           uu___1500
                                           x_bb2ec2be5f6148221e99f472ffb4f704_1
                                           (BoxInt 1)
                                           (ApplyTT
                                            x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                            x_64adf08d2b2db30b4ad332da089b0fde_5))
                                          @x9))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                        (and
                                         ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                         (or
                                          label_10
                                          ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                          (Valid
                                           ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                           (FStar.Seq.Base.equal
                                            uu___1500
                                            x_bb2ec2be5f6148221e99f472ffb4f704_1
                                            (FStar.Seq.Base.create
                                             uu___1500
                                             x_bb2ec2be5f6148221e99f472ffb4f704_1
                                             (BoxInt 1)
                                             (ApplyTT
                                              x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                              x_64adf08d2b2db30b4ad332da089b0fde_5))
                                            @x6)))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.unit)
                                             ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Algebra.CommMonoid.Fold.fst(70,4-70,17)
                                             (=
                                              (FStar.Seq.Base.create
                                               uu___1500
                                               x_bb2ec2be5f6148221e99f472ffb4f704_1
                                               (BoxInt 1)
                                               (ApplyTT
                                                x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                x_64adf08d2b2db30b4ad332da089b0fde_5))
                                              @x6))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                            (and
                                             (implies
                                              ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(71,34-71,35)
                                              (>
                                               (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                               (BoxInt_proj_0
                                                (Prims.op_Subtraction
                                                 x_ae567c2fb75be05905677af440075565_4
                                                 (BoxInt 1))))
                                              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(71,34-71,35)
                                              (or
                                               label_11
                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(71,34-71,35)
                                               (BoxBool_proj_0
                                                (FStar.IntegerIntervals.interval_condition
                                                 x_ae567c2fb75be05905677af440075565_4
                                                 (Prims.op_Addition
                                                  x_64adf08d2b2db30b4ad332da089b0fde_5
                                                  (BoxInt 1))
                                                 x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (FStar.IntegerIntervals.not_less_than
                                                   x_ae567c2fb75be05905677af440075565_4))
                                                 ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                 (= x_64adf08d2b2db30b4ad332da089b0fde_5 @x11))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x12
                                                     x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                    ;; def=FStar.Seq.Permutation.fsti(81,56-81,57); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                    (=
                                                     (ApplyTT
                                                      x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                      x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                     @x12))
                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(71,4-71,24)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x13 Prims.unit)
                                                       ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Algebra.CommMonoid.Fold.fst(71,4-71,24)
                                                       (Valid
                                                        ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Algebra.CommMonoid.Fold.fst(71,4-71,24)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                             uu___1500)
                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                           x_223d3463f00c034a8ae93fc752d40929_2)
                                                          (FStar.Seq.Permutation.foldm_snoc
                                                           uu___1500
                                                           x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                           x_223d3463f00c034a8ae93fc752d40929_2
                                                           x_889b9b0385e965713c4279e3fdcc301d_3
                                                           (FStar.Seq.Base.create
                                                            uu___1500
                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                            (BoxInt 1)
                                                            (ApplyTT
                                                             x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                             x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                         (ApplyTT
                                                          x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                          x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                      (and
                                                       (implies
                                                        ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(72,41-72,42)
                                                        (>
                                                         (BoxInt_proj_0
                                                          x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                         (BoxInt_proj_0
                                                          (Prims.op_Subtraction
                                                           x_ae567c2fb75be05905677af440075565_4
                                                           (BoxInt 1))))
                                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(72,41-72,42)
                                                        (or
                                                         label_12
                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(72,41-72,42)
                                                         (BoxBool_proj_0
                                                          (FStar.IntegerIntervals.interval_condition
                                                           x_ae567c2fb75be05905677af440075565_4
                                                           (Prims.op_Addition
                                                            x_64adf08d2b2db30b4ad332da089b0fde_5
                                                            (BoxInt 1))
                                                           x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                       (forall ((@x14 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x14
                                                            (FStar.IntegerIntervals.not_less_than
                                                             x_ae567c2fb75be05905677af440075565_4))
                                                           ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                           (=
                                                            x_64adf08d2b2db30b4ad332da089b0fde_5
                                                            @x14))
                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                          (forall ((@x15 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType
                                                               @x15
                                                               x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,21-24,22); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                              (=
                                                               (ApplyTT
                                                                x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                               @x15))
                                                             ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                             (and
                                                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                              (or
                                                               label_13
                                                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                               (Valid
                                                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                     uu___1500)
                                                                    x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                   x_223d3463f00c034a8ae93fc752d40929_2)
                                                                  (FStar.Seq.Permutation.foldm_snoc
                                                                   uu___1500
                                                                   x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                   x_223d3463f00c034a8ae93fc752d40929_2
                                                                   x_889b9b0385e965713c4279e3fdcc301d_3
                                                                   @x6))
                                                                 (ApplyTT
                                                                  x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                  x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                              (forall ((@x16 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x16 Prims.unit)
                                                                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                                  (Valid
                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Fold.fst(72,7-72,15)
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                        uu___1500)
                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                      x_223d3463f00c034a8ae93fc752d40929_2)
                                                                     (ApplyTT
                                                                      x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5))
                                                                    (FStar.Seq.Permutation.foldm_snoc
                                                                     uu___1500
                                                                     x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                     x_223d3463f00c034a8ae93fc752d40929_2
                                                                     x_889b9b0385e965713c4279e3fdcc301d_3
                                                                     @x6))))
                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                 (and
                                                                  (implies
                                                                   ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(73,25-73,26)
                                                                   (>
                                                                    (BoxInt_proj_0
                                                                     x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Subtraction
                                                                      x_ae567c2fb75be05905677af440075565_4
                                                                      (BoxInt 1))))
                                                                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(73,25-73,26)
                                                                   (or
                                                                    label_14
                                                                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(73,25-73,26)
                                                                    (BoxBool_proj_0
                                                                     (FStar.IntegerIntervals.interval_condition
                                                                      x_ae567c2fb75be05905677af440075565_4
                                                                      (Prims.op_Addition
                                                                       x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                       (BoxInt 1))
                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                  (forall ((@x17 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x17
                                                                       (FStar.IntegerIntervals.not_less_than
                                                                        x_ae567c2fb75be05905677af440075565_4))
                                                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                      (=
                                                                       x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                       @x17))
                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                     (forall ((@x18 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x18
                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,17-23,18); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                         (=
                                                                          (ApplyTT
                                                                           x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                           x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                          @x18))
                                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(73,7-73,18)
                                                                        (forall ((@x19 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x19 Prims.unit)
                                                                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(73,7-73,18)
                                                                            (Valid
                                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(73,7-73,18)
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                  uu___1500)
                                                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                x_223d3463f00c034a8ae93fc752d40929_2)
                                                                               (ApplyTT
                                                                                x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                x_64adf08d2b2db30b4ad332da089b0fde_5))
                                                                              (ApplyTT
                                                                               x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                               x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                           (and
                                                                            (implies
                                                                             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(74,45-74,46)
                                                                             (>
                                                                              (BoxInt_proj_0
                                                                               x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                              (BoxInt_proj_0
                                                                               (Prims.op_Subtraction
                                                                                x_ae567c2fb75be05905677af440075565_4
                                                                                (BoxInt 1))))
                                                                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(74,45-74,46)
                                                                             (or
                                                                              label_15
                                                                              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(74,45-74,46)
                                                                              (BoxBool_proj_0
                                                                               (FStar.IntegerIntervals.interval_condition
                                                                                x_ae567c2fb75be05905677af440075565_4
                                                                                (Prims.op_Addition
                                                                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                 (BoxInt 1))
                                                                                x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                            (forall ((@x20 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x20
                                                                                 (FStar.IntegerIntervals.not_less_than
                                                                                  x_ae567c2fb75be05905677af440075565_4))
                                                                                ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                (=
                                                                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                 @x20))
                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                               (forall ((@x21 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x21
                                                                                    x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,25-25,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                   (=
                                                                                    (ApplyTT
                                                                                     x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                     x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                                    @x21))
                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                  (and
                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                   (or
                                                                                    label_16
                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                    (Valid
                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                          uu___1500)
                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                       (FStar.Algebra.CommMonoid.Fold.fold
                                                                                        uu___1500
                                                                                        x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                        x_223d3463f00c034a8ae93fc752d40929_2
                                                                                        x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                        x_ae567c2fb75be05905677af440075565_4
                                                                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                        x_d5b247f19e63bf99931ed13ab9f0bb24_6))
                                                                                      (ApplyTT
                                                                                       x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                       x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                   (or
                                                                                    label_17
                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                    (Valid
                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                          uu___1500)
                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                       (ApplyTT
                                                                                        x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                        x_64adf08d2b2db30b4ad332da089b0fde_5))
                                                                                      (FStar.Seq.Permutation.foldm_snoc
                                                                                       uu___1500
                                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                       x_223d3463f00c034a8ae93fc752d40929_2
                                                                                       x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                       @x6))))
                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                   (forall
                                                                                     ((@x22 Term))
                                                                                    (! (implies
                                                                                      (and
                                                                                       (HasType
                                                                                        @x22
                                                                                        Prims.unit)
                                                                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                       (Valid
                                                                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          (ApplyTT
                                                                                           (ApplyTT
                                                                                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                             uu___1500)
                                                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                           x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                          (FStar.Algebra.CommMonoid.Fold.fold
                                                                                           uu___1500
                                                                                           x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                           x_223d3463f00c034a8ae93fc752d40929_2
                                                                                           x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                           x_ae567c2fb75be05905677af440075565_4
                                                                                           x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                           x_d5b247f19e63bf99931ed13ab9f0bb24_6))
                                                                                         (FStar.Seq.Permutation.foldm_snoc
                                                                                          uu___1500
                                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                          x_223d3463f00c034a8ae93fc752d40929_2
                                                                                          x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                          @x6))))
                                                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                      (Valid
                                                                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(74,7-74,19)
                                                                                       (ApplyTT
                                                                                        @x1
                                                                                        @x22)))
                                                                                     :qid @query.30))))
                                                                                 :qid @query.29)))
                                                                              :qid @query.28))))
                                                                          :qid @query.27)))
                                                                       :qid @query.26)))
                                                                    :qid @query.25))))
                                                                :qid @query.24))))
                                                            :qid @query.23)))
                                                         :qid @query.22))))
                                                     :qid @query.21)))
                                                  :qid @query.20)))
                                               :qid @query.19))))
                                           :qid @query.18))))
                                       :qid @query.17)))
                                    :qid @query.16)))
                                 :qid @query.15))))
                             :qid @query.14)))
                          :qid @query.13))))
                      :qid @query.11)))
                   :qid @query.10))))
               :qid @query.9))))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (not
             ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,5-68,10); use=FStar.Algebra.CommMonoid.Fold.fst(68,5-68,10)
             (=
              (Prims.op_Equality
               Prims.int
               x_64adf08d2b2db30b4ad332da089b0fde_5
               x_ae567c2fb75be05905677af440075565_4)
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,5-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,5-92,47)
                (=
                 (Prims.op_Equality
                  Prims.int
                  x_64adf08d2b2db30b4ad332da089b0fde_5
                  x_ae567c2fb75be05905677af440075565_4)
                 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                   ;; def=FStar.Algebra.CommMonoid.Fold.fst(76,8-76,30); use=FStar.Algebra.CommMonoid.Fold.fst(76,8-76,30)
                   (=
                    (FStar.Algebra.CommMonoid.Fold.fold
                     uu___1500
                     x_bb2ec2be5f6148221e99f472ffb4f704_1
                     x_223d3463f00c034a8ae93fc752d40929_2
                     x_889b9b0385e965713c4279e3fdcc301d_3
                     x_ae567c2fb75be05905677af440075565_4
                     x_64adf08d2b2db30b4ad332da089b0fde_5
                     x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                    @x3))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                  (and
                   ;; def=FStar.Algebra.CommMonoid.Fold.fst(77,43-77,47); use=FStar.Algebra.CommMonoid.Fold.fst(77,43-77,47)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.int)
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(77,43-77,47)
                       (BoxBool_proj_0
                        (FStar.IntegerIntervals.interval_condition
                         x_ae567c2fb75be05905677af440075565_4
                         (Prims.op_Addition
                          (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                          (BoxInt 1))
                         @x4)))
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(77,43-77,47)
                      (or
                       label_18
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(77,43-77,47)
                       (BoxBool_proj_0
                        (FStar.IntegerIntervals.interval_condition
                         x_ae567c2fb75be05905677af440075565_4
                         (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                         @x4))))
                     :qid @query.33))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e uu___1500))
                       ;; def=FStar.Algebra.CommMonoid.Fold.fst(63,30-77,15); use=FStar.Algebra.CommMonoid.Fold.fst(77,8-77,47)
                       (= x_d5b247f19e63bf99931ed13ab9f0bb24_6 @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(78,23-78,30)
                       (or
                        label_19
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(78,23-78,30)
                        (>=
                         (BoxInt_proj_0
                          (Prims.op_Subtraction
                           (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                           x_ae567c2fb75be05905677af440075565_4))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.nat)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                           (=
                            @x5
                            (Prims.op_Subtraction
                             (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                             x_ae567c2fb75be05905677af440075565_4)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                          (and
                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,57-78,58)
                           (or
                            label_20
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,57-78,58)
                            (BoxBool_proj_0
                             (FStar.IntegerIntervals.interval_condition
                              x_ae567c2fb75be05905677af440075565_4
                              (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                              x_ae567c2fb75be05905677af440075565_4)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.int)
                               ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                               (= x_ae567c2fb75be05905677af440075565_4 @x6))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                              (and
                               (implies
                                ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(78,59-78,60)
                                (>
                                 (BoxInt_proj_0 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                 (BoxInt_proj_0
                                  (Prims.op_Subtraction
                                   x_ae567c2fb75be05905677af440075565_4
                                   (BoxInt 1))))
                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,59-78,60)
                                (or
                                 label_21
                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,59-78,60)
                                 (BoxBool_proj_0
                                  (FStar.IntegerIntervals.interval_condition
                                   x_ae567c2fb75be05905677af440075565_4
                                   (Prims.op_Addition
                                    x_64adf08d2b2db30b4ad332da089b0fde_5
                                    (BoxInt 1))
                                   x_64adf08d2b2db30b4ad332da089b0fde_5))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (FStar.IntegerIntervals.not_less_than
                                     x_ae567c2fb75be05905677af440075565_4))
                                   ;; def=FStar.Seq.Permutation.fsti(116,25-116,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                   (= x_64adf08d2b2db30b4ad332da089b0fde_5 @x7))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x8
                                       (Tm_arrow_6cad913dda10212aa8274ec0676a1ec3 uu___1500))
                                      ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(78,18-78,61)
                                      (=
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Seq.Permutation.init_func_from_expr@tok
                                              uu___1500)
                                             x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                            x_ae567c2fb75be05905677af440075565_4)
                                           x_64adf08d2b2db30b4ad332da089b0fde_5)
                                          x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                         x_ae567c2fb75be05905677af440075565_4)
                                        x_64adf08d2b2db30b4ad332da089b0fde_5)
                                       @x8))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                     (and
                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61); use=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 Prims.int)
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61)
                                          (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0)))
                                          ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61)
                                          (<
                                           (BoxInt_proj_0 @x9)
                                           (BoxInt_proj_0
                                            (Prims.op_Subtraction
                                             (Prims.op_Addition
                                              x_64adf08d2b2db30b4ad332da089b0fde_5
                                              (BoxInt 1))
                                             x_ae567c2fb75be05905677af440075565_4))))
                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61)
                                         (or
                                          label_22
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(78,31-78,61)
                                          (BoxBool_proj_0
                                           (FStar.IntegerIntervals.interval_condition
                                            (BoxInt 0)
                                            (FStar.IntegerIntervals.closed_interval_size
                                             x_ae567c2fb75be05905677af440075565_4
                                             x_64adf08d2b2db30b4ad332da089b0fde_5)
                                            @x9))))
                                        :qid @query.39))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x9
                                           (Tm_arrow_56642b8ac2f84637bcc4147e7b7552ed uu___1500))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                          (=
                                           @x9
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Seq.Permutation.init_func_from_expr@tok
                                                  uu___1500)
                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                x_ae567c2fb75be05905677af440075565_4)
                                               x_64adf08d2b2db30b4ad332da089b0fde_5)
                                              x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                             x_ae567c2fb75be05905677af440075565_4)
                                            x_64adf08d2b2db30b4ad332da089b0fde_5))
                                          ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Seq.Permutation.init_func_from_expr@tok
                                                  uu___1500)
                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                x_ae567c2fb75be05905677af440075565_4)
                                               x_64adf08d2b2db30b4ad332da089b0fde_5)
                                              x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                             x_ae567c2fb75be05905677af440075565_4)
                                            x_64adf08d2b2db30b4ad332da089b0fde_5)
                                           @x9))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x10
                                              (FStar.Seq.Base.seq
                                               uu___1500
                                               x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                             ;; def=FStar.Algebra.CommMonoid.Fold.fst(78,8-78,61); use=FStar.Algebra.CommMonoid.Fold.fst(78,8-78,61)
                                             (=
                                              (FStar.Seq.Base.init
                                               uu___1500
                                               x_bb2ec2be5f6148221e99f472ffb4f704_1
                                               (Prims.op_Subtraction
                                                (Prims.op_Addition
                                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                                 (BoxInt 1))
                                                x_ae567c2fb75be05905677af440075565_4)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.Seq.Permutation.init_func_from_expr@tok
                                                      uu___1500)
                                                     x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                    x_ae567c2fb75be05905677af440075565_4)
                                                   x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                  x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                                 x_ae567c2fb75be05905677af440075565_4)
                                                x_64adf08d2b2db30b4ad332da089b0fde_5))
                                              @x10))
                                            ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                ;; def=FStar.Algebra.CommMonoid.Fold.fst(79,8-79,35); use=FStar.Algebra.CommMonoid.Fold.fst(79,8-79,35)
                                                (=
                                                 (FStar.Seq.Permutation.foldm_snoc
                                                  uu___1500
                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                  x_223d3463f00c034a8ae93fc752d40929_2
                                                  x_889b9b0385e965713c4279e3fdcc301d_3
                                                  @x10)
                                                 @x11))
                                               ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                               (and
                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(80,22-80,27)
                                                (or
                                                 label_23
                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(80,22-80,27)
                                                 (>=
                                                  (BoxInt_proj_0
                                                   (Prims.op_Subtraction
                                                    x_64adf08d2b2db30b4ad332da089b0fde_5
                                                    x_ae567c2fb75be05905677af440075565_4))
                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x12 Prims.nat)
                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                    (=
                                                     @x12
                                                     (Prims.op_Subtraction
                                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                                      x_ae567c2fb75be05905677af440075565_4)))
                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                   (and
                                                    ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(80,49-80,56)
                                                    (or
                                                     label_24
                                                     ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(80,49-80,56)
                                                     (>
                                                      (BoxInt_proj_0
                                                       (Prims.op_Subtraction
                                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                                        (BoxInt 1)))
                                                      (BoxInt_proj_0
                                                       (Prims.op_Subtraction
                                                        x_ae567c2fb75be05905677af440075565_4
                                                        (BoxInt 1)))))
                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                    (forall ((@x13 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x13
                                                         (FStar.IntegerIntervals.not_less_than
                                                          x_ae567c2fb75be05905677af440075565_4))
                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                        (=
                                                         @x13
                                                         (Prims.op_Subtraction
                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                          (BoxInt 1))))
                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                       (and
                                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,57-80,58)
                                                        (or
                                                         label_25
                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,57-80,58)
                                                         (BoxBool_proj_0
                                                          (FStar.IntegerIntervals.interval_condition
                                                           x_ae567c2fb75be05905677af440075565_4
                                                           (Prims.op_Addition
                                                            (Prims.op_Subtraction
                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                             (BoxInt 1))
                                                            (BoxInt 1))
                                                           x_ae567c2fb75be05905677af440075565_4)))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                        (forall ((@x14 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x14 Prims.int)
                                                            ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                            (=
                                                             x_ae567c2fb75be05905677af440075565_4
                                                             @x14))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                           (and
                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,59-80,64)
                                                            (or
                                                             label_26
                                                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,59-80,64)
                                                             (BoxBool_proj_0
                                                              (FStar.IntegerIntervals.interval_condition
                                                               x_ae567c2fb75be05905677af440075565_4
                                                               (Prims.op_Addition
                                                                (Prims.op_Subtraction
                                                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                 (BoxInt 1))
                                                                (BoxInt 1))
                                                               (Prims.op_Subtraction
                                                                x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                (BoxInt 1)))))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                            (forall ((@x15 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x15
                                                                 (FStar.IntegerIntervals.ifrom_ito
                                                                  x_ae567c2fb75be05905677af440075565_4
                                                                  (Prims.op_Subtraction
                                                                   x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                   (BoxInt 1))))
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                (=
                                                                 @x15
                                                                 (Prims.op_Subtraction
                                                                  x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                  (BoxInt 1))))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                               (forall ((@x16 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x16
                                                                    (Tm_arrow_166f919198625510fa87e4f575ae3e5e
                                                                     uu___1500))
                                                                   ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(80,17-80,65)
                                                                   (=
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.Seq.Permutation.init_func_from_expr@tok
                                                                           uu___1500)
                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                         x_ae567c2fb75be05905677af440075565_4)
                                                                        (Prims.op_Subtraction
                                                                         x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                         (BoxInt 1)))
                                                                       @x4)
                                                                      x_ae567c2fb75be05905677af440075565_4)
                                                                     (Prims.op_Subtraction
                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                      (BoxInt 1)))
                                                                    @x16))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                  (and
                                                                   ;; def=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65); use=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65)
                                                                   (forall ((@x17 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x17 Prims.int)
                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65)
                                                                       (>=
                                                                        (BoxInt_proj_0 @x17)
                                                                        (BoxInt_proj_0 (BoxInt 0)))
                                                                       ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65)
                                                                       (<
                                                                        (BoxInt_proj_0 @x17)
                                                                        (BoxInt_proj_0
                                                                         (Prims.op_Subtraction
                                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                          x_ae567c2fb75be05905677af440075565_4))))
                                                                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65)
                                                                      (or
                                                                       label_27
                                                                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(80,28-80,65)
                                                                       (BoxBool_proj_0
                                                                        (FStar.IntegerIntervals.interval_condition
                                                                         (BoxInt 0)
                                                                         (FStar.IntegerIntervals.closed_interval_size
                                                                          x_ae567c2fb75be05905677af440075565_4
                                                                          (Prims.op_Subtraction
                                                                           x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                           (BoxInt 1)))
                                                                         @x17))))
                                                                     :qid @query.48))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                   (forall ((@x17 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x17
                                                                        (Tm_arrow_ab27cd9a69ca63f13d30bd013d1d3a63
                                                                         uu___1500))
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                       (=
                                                                        @x17
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.Seq.Permutation.init_func_from_expr@tok
                                                                               uu___1500)
                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                             x_ae567c2fb75be05905677af440075565_4)
                                                                            (Prims.op_Subtraction
                                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                             (BoxInt 1)))
                                                                           @x4)
                                                                          x_ae567c2fb75be05905677af440075565_4)
                                                                         (Prims.op_Subtraction
                                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                          (BoxInt 1))))
                                                                       ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                       (=
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.Seq.Permutation.init_func_from_expr@tok
                                                                               uu___1500)
                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                             x_ae567c2fb75be05905677af440075565_4)
                                                                            (Prims.op_Subtraction
                                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                             (BoxInt 1)))
                                                                           @x4)
                                                                          x_ae567c2fb75be05905677af440075565_4)
                                                                         (Prims.op_Subtraction
                                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                          (BoxInt 1)))
                                                                        @x17))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                      (forall ((@x18 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType
                                                                           @x18
                                                                           (FStar.Seq.Base.seq
                                                                            uu___1500
                                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                                                          ;; def=FStar.Algebra.CommMonoid.Fold.fst(80,8-80,65); use=FStar.Algebra.CommMonoid.Fold.fst(80,8-80,65)
                                                                          (=
                                                                           (FStar.Seq.Base.init
                                                                            uu___1500
                                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                            (Prims.op_Subtraction
                                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                             x_ae567c2fb75be05905677af440075565_4)
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (FStar.Seq.Permutation.init_func_from_expr@tok
                                                                                   uu___1500)
                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                 x_ae567c2fb75be05905677af440075565_4)
                                                                                (Prims.op_Subtraction
                                                                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                 (BoxInt 1)))
                                                                               @x4)
                                                                              x_ae567c2fb75be05905677af440075565_4)
                                                                             (Prims.op_Subtraction
                                                                              x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                              (BoxInt 1))))
                                                                           @x18))
                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                         (and
                                                                          ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(81,27-81,32)
                                                                          (or
                                                                           label_28
                                                                           ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(81,27-81,32)
                                                                           (>
                                                                            (BoxInt_proj_0
                                                                             (Prims.op_Subtraction
                                                                              x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                              (BoxInt 1)))
                                                                            (BoxInt_proj_0
                                                                             (Prims.op_Subtraction
                                                                              x_ae567c2fb75be05905677af440075565_4
                                                                              (BoxInt 1)))))
                                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                          (forall ((@x19 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x19
                                                                               (FStar.IntegerIntervals.not_less_than
                                                                                x_ae567c2fb75be05905677af440075565_4))
                                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                              (=
                                                                               @x19
                                                                               (Prims.op_Subtraction
                                                                                x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                (BoxInt 1))))
                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                             (and
                                                                              ;; def=FStar.Algebra.CommMonoid.Fold.fst(81,33-81,37); use=FStar.Algebra.CommMonoid.Fold.fst(81,33-81,37)
                                                                              (forall ((@x20 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x20
                                                                                   Prims.int)
                                                                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(81,33-81,37)
                                                                                  (BoxBool_proj_0
                                                                                   (FStar.IntegerIntervals.interval_condition
                                                                                    x_ae567c2fb75be05905677af440075565_4
                                                                                    (Prims.op_Addition
                                                                                     (Prims.op_Subtraction
                                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                      (BoxInt 1))
                                                                                     (BoxInt 1))
                                                                                    @x20)))
                                                                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(81,33-81,37)
                                                                                 (or
                                                                                  label_29
                                                                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(81,33-81,37)
                                                                                  (BoxBool_proj_0
                                                                                   (FStar.IntegerIntervals.interval_condition
                                                                                    x_ae567c2fb75be05905677af440075565_4
                                                                                    (Prims.op_Addition
                                                                                     x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                     (BoxInt 1))
                                                                                    @x20))))
                                                                                :qid @query.52))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                              (forall ((@x20 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x20
                                                                                   (Tm_arrow_cc09571ad1d07532910ecc27fe0ee43e
                                                                                    uu___1500))
                                                                                  ;; def=FStar.Algebra.CommMonoid.Fold.fsti(54,40-54,44); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                  (=
                                                                                   x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                   @x20))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                 (forall
                                                                                   ((@x21 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x21
                                                                                      x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                     ;; def=FStar.Algebra.CommMonoid.Fold.fst(81,8-81,37); use=FStar.Algebra.CommMonoid.Fold.fst(81,8-81,37)
                                                                                     (=
                                                                                      (FStar.Algebra.CommMonoid.Fold.fold
                                                                                       uu___1500
                                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                       x_223d3463f00c034a8ae93fc752d40929_2
                                                                                       x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                       x_ae567c2fb75be05905677af440075565_4
                                                                                       (Prims.op_Subtraction
                                                                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                        (BoxInt 1))
                                                                                       x_d5b247f19e63bf99931ed13ab9f0bb24_6)
                                                                                      @x21))
                                                                                    ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                    (forall
                                                                                      ((@x22 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x22
                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                        ;; def=FStar.Algebra.CommMonoid.Fold.fst(82,8-82,38); use=FStar.Algebra.CommMonoid.Fold.fst(82,8-82,38)
                                                                                        (=
                                                                                         (FStar.Seq.Permutation.foldm_snoc
                                                                                          uu___1500
                                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                          x_223d3463f00c034a8ae93fc752d40929_2
                                                                                          x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                          @x18)
                                                                                         @x22))
                                                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                       (and
                                                                                        (implies
                                                                                         ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(83,20-83,21)
                                                                                         (>
                                                                                          (BoxInt_proj_0
                                                                                           x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                                          (BoxInt_proj_0
                                                                                           (Prims.op_Subtraction
                                                                                            x_ae567c2fb75be05905677af440075565_4
                                                                                            (BoxInt
                                                                                             1))))
                                                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(83,20-83,21)
                                                                                         (or
                                                                                          label_30
                                                                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(83,20-83,21)
                                                                                          (BoxBool_proj_0
                                                                                           (FStar.IntegerIntervals.interval_condition
                                                                                            x_ae567c2fb75be05905677af440075565_4
                                                                                            (Prims.op_Addition
                                                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                             (BoxInt
                                                                                              1))
                                                                                            x_64adf08d2b2db30b4ad332da089b0fde_5))))
                                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                        (forall
                                                                                          ((@x23
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x23
                                                                                             (FStar.IntegerIntervals.not_less_than
                                                                                              x_ae567c2fb75be05905677af440075565_4))
                                                                                            ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                            (=
                                                                                             x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                             @x23))
                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                           (forall
                                                                                             ((@x24
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x24
                                                                                                x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                               ;; def=FStar.Algebra.CommMonoid.Fold.fst(83,8-83,21); use=FStar.Algebra.CommMonoid.Fold.fst(83,8-83,21)
                                                                                               (=
                                                                                                (ApplyTT
                                                                                                 x_d5b247f19e63bf99931ed13ab9f0bb24_6
                                                                                                 x_64adf08d2b2db30b4ad332da089b0fde_5)
                                                                                                @x24))
                                                                                              ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                              (forall
                                                                                                ((@x25
                                                                                                  Term))
                                                                                               (! (implies
                                                                                                 (and
                                                                                                  (HasType
                                                                                                   @x25
                                                                                                   (Tm_arrow_402d91cee88d909a27457eb27a27d48b
                                                                                                    uu___1500))
                                                                                                  ;; def=FStar.Algebra.CommMonoid.Fold.fst(84,8-84,20); use=FStar.Algebra.CommMonoid.Fold.fst(84,8-84,20)
                                                                                                  (=
                                                                                                   (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult
                                                                                                    uu___1500
                                                                                                    x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                    x_223d3463f00c034a8ae93fc752d40929_2
                                                                                                    x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                   @x25))
                                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                 (and
                                                                                                  ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(85,31-85,36)
                                                                                                  (or
                                                                                                   label_31
                                                                                                   ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(85,31-85,36)
                                                                                                   (>
                                                                                                    (BoxInt_proj_0
                                                                                                     (Prims.op_Subtraction
                                                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                      (BoxInt
                                                                                                       1)))
                                                                                                    (BoxInt_proj_0
                                                                                                     (Prims.op_Subtraction
                                                                                                      x_ae567c2fb75be05905677af440075565_4
                                                                                                      (BoxInt
                                                                                                       1)))))
                                                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                  (forall
                                                                                                    ((@x26
                                                                                                      Term))
                                                                                                   (! (implies
                                                                                                     (and
                                                                                                      (HasType
                                                                                                       @x26
                                                                                                       (FStar.IntegerIntervals.not_less_than
                                                                                                        x_ae567c2fb75be05905677af440075565_4))
                                                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                      (=
                                                                                                       @x26
                                                                                                       (Prims.op_Subtraction
                                                                                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                        (BoxInt
                                                                                                         1))))
                                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                     (and
                                                                                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(85,37-85,44)
                                                                                                      (or
                                                                                                       label_32
                                                                                                       ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(85,37-85,44)
                                                                                                       (Valid
                                                                                                        ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(85,37-85,44)
                                                                                                        (Prims.precedes
                                                                                                         U_zero
                                                                                                         U_zero
                                                                                                         Prims.int
                                                                                                         Prims.int
                                                                                                         (Prims.op_Subtraction
                                                                                                          (Prims.op_Subtraction
                                                                                                           x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                           (BoxInt
                                                                                                            1))
                                                                                                          x_ae567c2fb75be05905677af440075565_4)
                                                                                                         (Prims.op_Subtraction
                                                                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                          x_ae567c2fb75be05905677af440075565_4))))
                                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                      (forall
                                                                                                        ((@x27
                                                                                                          Term))
                                                                                                       (! (implies
                                                                                                         (and
                                                                                                          (HasType
                                                                                                           @x27
                                                                                                           (Tm_arrow_f0ba2bccd382d2bc9141908e1746ee93
                                                                                                            uu___1500))
                                                                                                          ;; def=FStar.Algebra.CommMonoid.Fold.fsti(84,27-84,31); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                          (=
                                                                                                           @x4
                                                                                                           @x27))
                                                                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(85,4-85,25)
                                                                                                         (forall
                                                                                                           ((@x28
                                                                                                             Term))
                                                                                                          (! (implies
                                                                                                            (and
                                                                                                             (HasType
                                                                                                              @x28
                                                                                                              Prims.unit)
                                                                                                             ;; def=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70); use=FStar.Algebra.CommMonoid.Fold.fst(85,4-85,25)
                                                                                                             (Valid
                                                                                                              ;; def=FStar.Algebra.CommMonoid.Fold.fsti(85,19-87,70); use=FStar.Algebra.CommMonoid.Fold.fst(85,4-85,25)
                                                                                                              (ApplyTT
                                                                                                               (ApplyTT
                                                                                                                (ApplyTT
                                                                                                                 (ApplyTT
                                                                                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                   uu___1500)
                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                 x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                (FStar.Algebra.CommMonoid.Fold.fold
                                                                                                                 uu___1500
                                                                                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                 x_223d3463f00c034a8ae93fc752d40929_2
                                                                                                                 x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                                                 x_ae567c2fb75be05905677af440075565_4
                                                                                                                 (Prims.op_Subtraction
                                                                                                                  x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                                  (BoxInt
                                                                                                                   1))
                                                                                                                 @x4))
                                                                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                                                                uu___1500
                                                                                                                x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                x_223d3463f00c034a8ae93fc752d40929_2
                                                                                                                x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                                                (FStar.Seq.Base.init
                                                                                                                 uu___1500
                                                                                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                 (FStar.IntegerIntervals.closed_interval_size
                                                                                                                  x_ae567c2fb75be05905677af440075565_4
                                                                                                                  (Prims.op_Subtraction
                                                                                                                   x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                                   (BoxInt
                                                                                                                    1)))
                                                                                                                 (ApplyTT
                                                                                                                  (ApplyTT
                                                                                                                   (ApplyTT
                                                                                                                    (ApplyTT
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (FStar.Seq.Permutation.init_func_from_expr@tok
                                                                                                                        uu___1500)
                                                                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                      x_ae567c2fb75be05905677af440075565_4)
                                                                                                                     (Prims.op_Subtraction
                                                                                                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                                      (BoxInt
                                                                                                                       1)))
                                                                                                                    @x4)
                                                                                                                   x_ae567c2fb75be05905677af440075565_4)
                                                                                                                  (Prims.op_Subtraction
                                                                                                                   x_64adf08d2b2db30b4ad332da089b0fde_5
                                                                                                                   (BoxInt
                                                                                                                    1))))))))
                                                                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(86,7-86,20)
                                                                                                            (forall
                                                                                                              ((@x29
                                                                                                                Term))
                                                                                                             (! (implies
                                                                                                               (and
                                                                                                                (HasType
                                                                                                                 @x29
                                                                                                                 Prims.unit)
                                                                                                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Fold.fst(86,7-86,20)
                                                                                                                (Valid
                                                                                                                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Fold.fst(86,7-86,20)
                                                                                                                 (ApplyTT
                                                                                                                  (ApplyTT
                                                                                                                   (ApplyTT
                                                                                                                    (ApplyTT
                                                                                                                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                      uu___1500)
                                                                                                                     x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                    x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                   (ApplyTT
                                                                                                                    (ApplyTT
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (ApplyTT
                                                                                                                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                                                         uu___1500)
                                                                                                                        x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                       x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                      x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                                     @x24)
                                                                                                                    @x22))
                                                                                                                  (ApplyTT
                                                                                                                   (ApplyTT
                                                                                                                    (ApplyTT
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                                                        uu___1500)
                                                                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                      x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                     x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                                    @x22)
                                                                                                                   @x24))))
                                                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(87,7-87,18)
                                                                                                               (forall
                                                                                                                 ((@x30
                                                                                                                   Term))
                                                                                                                (! (implies
                                                                                                                  (and
                                                                                                                   (HasType
                                                                                                                    @x30
                                                                                                                    Prims.unit)
                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(87,7-87,18)
                                                                                                                   (Valid
                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(87,7-87,18)
                                                                                                                    (ApplyTT
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (ApplyTT
                                                                                                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                         uu___1500)
                                                                                                                        x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                       x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                      @x24)
                                                                                                                     @x24)))
                                                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                  (and
                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                   (or
                                                                                                                    label_33
                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                    (Valid
                                                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (ApplyTT
                                                                                                                        (ApplyTT
                                                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                          uu___1500)
                                                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                       @x21)
                                                                                                                      @x22)))
                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                   (or
                                                                                                                    label_34
                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                    (Valid
                                                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                     (ApplyTT
                                                                                                                      (ApplyTT
                                                                                                                       (ApplyTT
                                                                                                                        (ApplyTT
                                                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                          uu___1500)
                                                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                       @x24)
                                                                                                                      @x24)))
                                                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                   (forall
                                                                                                                     ((@x31
                                                                                                                       Term))
                                                                                                                    (! (implies
                                                                                                                      (and
                                                                                                                       (HasType
                                                                                                                        @x31
                                                                                                                        Prims.unit)
                                                                                                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                       (Valid
                                                                                                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Fold.fst(88,7-88,17)
                                                                                                                        (ApplyTT
                                                                                                                         (ApplyTT
                                                                                                                          (ApplyTT
                                                                                                                           (ApplyTT
                                                                                                                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                             uu___1500)
                                                                                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                           x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                          (ApplyTT
                                                                                                                           (ApplyTT
                                                                                                                            (ApplyTT
                                                                                                                             (ApplyTT
                                                                                                                              (ApplyTT
                                                                                                                               (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                                                                uu___1500)
                                                                                                                               x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                              x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                             x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                                            @x21)
                                                                                                                           @x24))
                                                                                                                         (ApplyTT
                                                                                                                          (ApplyTT
                                                                                                                           (ApplyTT
                                                                                                                            (ApplyTT
                                                                                                                             (ApplyTT
                                                                                                                              (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                                                               uu___1500)
                                                                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                             x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                            x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                                           @x22)
                                                                                                                          @x24))))
                                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                      (and
                                                                                                                       ;; def=FStar.Seq.Permutation.fsti(163,39-163,51); use=FStar.Algebra.CommMonoid.Fold.fst(89,32-89,39)
                                                                                                                       (or
                                                                                                                        label_35
                                                                                                                        ;; def=FStar.Seq.Permutation.fsti(163,39-163,51); use=FStar.Algebra.CommMonoid.Fold.fst(89,32-89,39)
                                                                                                                        (>
                                                                                                                         (BoxInt_proj_0
                                                                                                                          (FStar.Seq.Base.length
                                                                                                                           uu___1500
                                                                                                                           x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                           @x10))
                                                                                                                         (BoxInt_proj_0
                                                                                                                          (BoxInt
                                                                                                                           0))))
                                                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                       (forall
                                                                                                                         ((@x32
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x32
                                                                                                                            (FStar.Seq.Base.seq
                                                                                                                             uu___1500
                                                                                                                             x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                                                                                                           ;; def=FStar.Seq.Permutation.fsti(163,30-163,31); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                           (=
                                                                                                                            @x10
                                                                                                                            @x32))
                                                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(89,4-89,28)
                                                                                                                          (forall
                                                                                                                            ((@x33
                                                                                                                              Term))
                                                                                                                           (! (implies
                                                                                                                             (and
                                                                                                                              (HasType
                                                                                                                               @x33
                                                                                                                               Prims.unit)
                                                                                                                              ;; def=FStar.Seq.Permutation.fsti(164,10-165,71); use=FStar.Algebra.CommMonoid.Fold.fst(89,4-89,28)
                                                                                                                              (=
                                                                                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                uu___1500
                                                                                                                                x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                x_223d3463f00c034a8ae93fc752d40929_2
                                                                                                                                x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                                                                @x10)
                                                                                                                               (ApplyTT
                                                                                                                                (ApplyTT
                                                                                                                                 (ApplyTT
                                                                                                                                  (ApplyTT
                                                                                                                                   (ApplyTT
                                                                                                                                    (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                                                                     uu___1500)
                                                                                                                                    x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                   x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                  x_889b9b0385e965713c4279e3fdcc301d_3)
                                                                                                                                 (FStar.Pervasives.Native.snd
                                                                                                                                  uu___1500
                                                                                                                                  uu___1500
                                                                                                                                  (FStar.Seq.Base.seq
                                                                                                                                   uu___1500
                                                                                                                                   x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                  (FStar.Seq.Properties.un_snoc
                                                                                                                                   uu___1500
                                                                                                                                   x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                   @x10)))
                                                                                                                                (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                 uu___1500
                                                                                                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                 x_223d3463f00c034a8ae93fc752d40929_2
                                                                                                                                 x_889b9b0385e965713c4279e3fdcc301d_3
                                                                                                                                 (FStar.Pervasives.Native.fst
                                                                                                                                  uu___1500
                                                                                                                                  uu___1500
                                                                                                                                  (FStar.Seq.Base.seq
                                                                                                                                   uu___1500
                                                                                                                                   x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                  (FStar.Seq.Properties.un_snoc
                                                                                                                                   uu___1500
                                                                                                                                   x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                   @x10))))))
                                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                             (and
                                                                                                                              ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Algebra.CommMonoid.Fold.fst(90,39-90,46)
                                                                                                                              (or
                                                                                                                               label_36
                                                                                                                               ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Algebra.CommMonoid.Fold.fst(90,39-90,46)
                                                                                                                               (not
                                                                                                                                (=
                                                                                                                                 (FStar.Seq.Base.length
                                                                                                                                  uu___1500
                                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                  @x10)
                                                                                                                                 (BoxInt
                                                                                                                                  0))))
                                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                              (forall
                                                                                                                                ((@x34
                                                                                                                                  Term))
                                                                                                                               (! (implies
                                                                                                                                 (and
                                                                                                                                  (HasType
                                                                                                                                   @x34
                                                                                                                                   (FStar.Seq.Base.seq
                                                                                                                                    uu___1500
                                                                                                                                    x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                                                                                                                  ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                  (=
                                                                                                                                   @x10
                                                                                                                                   @x34))
                                                                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                 (forall
                                                                                                                                   ((@x35
                                                                                                                                     Term))
                                                                                                                                  (! (implies
                                                                                                                                    (and
                                                                                                                                     (HasType
                                                                                                                                      @x35
                                                                                                                                      (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962
                                                                                                                                       uu___1500
                                                                                                                                       @x10))
                                                                                                                                     ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Algebra.CommMonoid.Fold.fst(90,30-90,47)
                                                                                                                                     (=
                                                                                                                                      (FStar.Seq.Properties.un_snoc
                                                                                                                                       uu___1500
                                                                                                                                       x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                       @x10)
                                                                                                                                      @x35))
                                                                                                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                    (forall
                                                                                                                                      ((@x36
                                                                                                                                        Term))
                                                                                                                                     (! (implies
                                                                                                                                       (and
                                                                                                                                        (HasType
                                                                                                                                         @x36
                                                                                                                                         (Tm_refine_d40a0ec61bfb56fac73f40c8f5dc8962
                                                                                                                                          uu___1500
                                                                                                                                          @x10))
                                                                                                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                        (=
                                                                                                                                         @x36
                                                                                                                                         (FStar.Seq.Properties.un_snoc
                                                                                                                                          uu___1500
                                                                                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                          @x10))
                                                                                                                                        ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                        (=
                                                                                                                                         (FStar.Seq.Properties.un_snoc
                                                                                                                                          uu___1500
                                                                                                                                          x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                          @x10)
                                                                                                                                         @x36))
                                                                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                       (forall
                                                                                                                                         ((@x37
                                                                                                                                           Term))
                                                                                                                                        (! (implies
                                                                                                                                          (and
                                                                                                                                           (HasType
                                                                                                                                            @x37
                                                                                                                                            (FStar.Seq.Base.seq
                                                                                                                                             uu___1500
                                                                                                                                             x_bb2ec2be5f6148221e99f472ffb4f704_1))
                                                                                                                                           ;; def=FStar.Seq.Base.fsti(187,42-187,44); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
                                                                                                                                           (=
                                                                                                                                            (FStar.Pervasives.Native.fst
                                                                                                                                             uu___1500
                                                                                                                                             uu___1500
                                                                                                                                             (FStar.Seq.Base.seq
                                                                                                                                              uu___1500
                                                                                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                             x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                             (FStar.Seq.Properties.un_snoc
                                                                                                                                              uu___1500
                                                                                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                              @x10))
                                                                                                                                            @x37))
                                                                                                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                          (and
                                                                                                                                           ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                           (or
                                                                                                                                            label_37
                                                                                                                                            ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                            (Valid
                                                                                                                                             ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                             (FStar.Seq.Base.equal
                                                                                                                                              uu___1500
                                                                                                                                              x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                              @x18
                                                                                                                                              (FStar.Pervasives.Native.fst
                                                                                                                                               uu___1500
                                                                                                                                               uu___1500
                                                                                                                                               (FStar.Seq.Base.seq
                                                                                                                                                uu___1500
                                                                                                                                                x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                               x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                               (FStar.Seq.Properties.un_snoc
                                                                                                                                                uu___1500
                                                                                                                                                x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                                @x10)))))
                                                                                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                           (forall
                                                                                                                                             ((@x38
                                                                                                                                               Term))
                                                                                                                                            (! (implies
                                                                                                                                              (and
                                                                                                                                               (HasType
                                                                                                                                                @x38
                                                                                                                                                Prims.unit)
                                                                                                                                               ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Algebra.CommMonoid.Fold.fst(90,4-90,17)
                                                                                                                                               (=
                                                                                                                                                @x18
                                                                                                                                                (FStar.Pervasives.Native.fst
                                                                                                                                                 uu___1500
                                                                                                                                                 uu___1500
                                                                                                                                                 (FStar.Seq.Base.seq
                                                                                                                                                  uu___1500
                                                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                 x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                                 (FStar.Seq.Properties.un_snoc
                                                                                                                                                  uu___1500
                                                                                                                                                  x_bb2ec2be5f6148221e99f472ffb4f704_1
                                                                                                                                                  @x10))))
                                                                                                                                              ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                              (and
                                                                                                                                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                               (or
                                                                                                                                                label_38
                                                                                                                                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                                (Valid
                                                                                                                                                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                                 (ApplyTT
                                                                                                                                                  (ApplyTT
                                                                                                                                                   (ApplyTT
                                                                                                                                                    (ApplyTT
                                                                                                                                                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                      uu___1500)
                                                                                                                                                     x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                    x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                                   @x11)
                                                                                                                                                  (ApplyTT
                                                                                                                                                   (ApplyTT
                                                                                                                                                    @x25
                                                                                                                                                    @x22)
                                                                                                                                                   @x24))))
                                                                                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                               (forall
                                                                                                                                                 ((@x39
                                                                                                                                                   Term))
                                                                                                                                                (! (implies
                                                                                                                                                  (and
                                                                                                                                                   (HasType
                                                                                                                                                    @x39
                                                                                                                                                    Prims.unit)
                                                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                                   (Valid
                                                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Fold.fst(91,7-91,15)
                                                                                                                                                    (ApplyTT
                                                                                                                                                     (ApplyTT
                                                                                                                                                      (ApplyTT
                                                                                                                                                       (ApplyTT
                                                                                                                                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                         uu___1500)
                                                                                                                                                        x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                       x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                                      (ApplyTT
                                                                                                                                                       (ApplyTT
                                                                                                                                                        @x25
                                                                                                                                                        @x22)
                                                                                                                                                       @x24))
                                                                                                                                                     @x11)))
                                                                                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                  (and
                                                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                   (or
                                                                                                                                                    label_39
                                                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                    (Valid
                                                                                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                     (ApplyTT
                                                                                                                                                      (ApplyTT
                                                                                                                                                       (ApplyTT
                                                                                                                                                        (ApplyTT
                                                                                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                          uu___1500)
                                                                                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                                       @x3)
                                                                                                                                                      (ApplyTT
                                                                                                                                                       (ApplyTT
                                                                                                                                                        @x25
                                                                                                                                                        @x22)
                                                                                                                                                       @x24))))
                                                                                                                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                   (or
                                                                                                                                                    label_40
                                                                                                                                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                    (Valid
                                                                                                                                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                     (ApplyTT
                                                                                                                                                      (ApplyTT
                                                                                                                                                       (ApplyTT
                                                                                                                                                        (ApplyTT
                                                                                                                                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                          uu___1500)
                                                                                                                                                         x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                        x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                                       (ApplyTT
                                                                                                                                                        (ApplyTT
                                                                                                                                                         @x25
                                                                                                                                                         @x22)
                                                                                                                                                        @x24))
                                                                                                                                                      @x11)))
                                                                                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                   (forall
                                                                                                                                                     ((@x40
                                                                                                                                                       Term))
                                                                                                                                                    (! (implies
                                                                                                                                                      (and
                                                                                                                                                       (HasType
                                                                                                                                                        @x40
                                                                                                                                                        Prims.unit)
                                                                                                                                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                       (Valid
                                                                                                                                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                        (ApplyTT
                                                                                                                                                         (ApplyTT
                                                                                                                                                          (ApplyTT
                                                                                                                                                           (ApplyTT
                                                                                                                                                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                             uu___1500)
                                                                                                                                                            x_bb2ec2be5f6148221e99f472ffb4f704_1)
                                                                                                                                                           x_223d3463f00c034a8ae93fc752d40929_2)
                                                                                                                                                          @x3)
                                                                                                                                                         @x11)))
                                                                                                                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                      (Valid
                                                                                                                                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(92,7-92,19)
                                                                                                                                                       (ApplyTT
                                                                                                                                                        @x1
                                                                                                                                                        @x40)))
                                                                                                                                                     :qid
                                                                                                                                                      @query.73))))
                                                                                                                                                 :qid
                                                                                                                                                  @query.72))))
                                                                                                                                             :qid
                                                                                                                                              @query.71))))
                                                                                                                                         :qid
                                                                                                                                          @query.70)))
                                                                                                                                      :qid
                                                                                                                                       @query.69)))
                                                                                                                                   :qid
                                                                                                                                    @query.68)))
                                                                                                                                :qid
                                                                                                                                 @query.67))))
                                                                                                                            :qid
                                                                                                                             @query.66)))
                                                                                                                         :qid
                                                                                                                          @query.65))))
                                                                                                                     :qid
                                                                                                                      @query.64))))
                                                                                                                 :qid
                                                                                                                  @query.63)))
                                                                                                              :qid
                                                                                                               @query.62)))
                                                                                                           :qid
                                                                                                            @query.61)))
                                                                                                        :qid
                                                                                                         @query.60))))
                                                                                                    :qid
                                                                                                     @query.59))))
                                                                                                :qid
                                                                                                 @query.58)))
                                                                                             :qid
                                                                                              @query.57)))
                                                                                          :qid
                                                                                           @query.56))))
                                                                                      :qid @query.55)))
                                                                                   :qid @query.54)))
                                                                                :qid @query.53))))
                                                                            :qid @query.51))))
                                                                        :qid @query.50)))
                                                                     :qid @query.49))))
                                                                 :qid @query.47)))
                                                              :qid @query.46))))
                                                          :qid @query.45))))
                                                      :qid @query.44))))
                                                  :qid @query.43))))
                                              :qid @query.42)))
                                           :qid @query.41)))
                                        :qid @query.40))))
                                    :qid @query.38)))
                                 :qid @query.37))))
                             :qid @query.36))))
                         :qid @query.35))))
                     :qid @query.34))))
                 :qid @query.32)))
              :qid @query.31)))))
         :qid @query.7)))
      :qid @query.5))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_40")
(echo "label_39")
(echo "label_38")
(echo "label_37")
(echo "label_36")
(echo "label_35")
(echo "label_34")
(echo "label_33")
(echo "label_32")
(echo "label_31")
(echo "label_30")
(echo "label_29")
(echo "label_28")
(echo "label_27")
(echo "label_26")
(echo "label_25")
(echo "label_24")
(echo "label_23")
(echo "label_22")
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1500 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_bde55fac2cbef43a5faa6b67c5378240 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bde55fac2cbef43a5faa6b67c5378240))
  :named refinement_kinding_Tm_refine_bde55fac2cbef43a5faa6b67c5378240))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x4 @x3 @x7 @u2))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
      (Valid
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction @x3 @x4)
        (Prims.op_Subtraction @x5 @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_bde55fac2cbef43a5faa6b67c5378240))
  :named refinement_interpretation_Tm_refine_bde55fac2cbef43a5faa6b67c5378240))
; haseq for Tm_refine_bde55fac2cbef43a5faa6b67c5378240
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(68,2-92,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x2 @x1 @x5 @u0))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_bde55fac2cbef43a5faa6b67c5378240))
  :named haseqTm_refine_bde55fac2cbef43a5faa6b67c5378240))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(85,4-87,71); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; i: under (closed_interval_size a b) -> c
(declare-fun Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 (Term Term Term Universe) Term)
; kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Seq.Permutation.fsti(117,28-117,60); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok @u0) @x1) @x2)
          @x3)
         @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((FStar.Seq.Permutation.init_func_from_expr @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_c31349c3e02fc7c0ecc6e8c52d69d3e0))
  :named @kick_partial_app_c31349c3e02fc7c0ecc6e8c52d69d3e0))
; Encoding query formula : forall (c: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq) (a: Prims.int)
;   (b: FStar.IntegerIntervals.not_less_than a) (expr: (_: FStar.IntegerIntervals.ifrom_ito a b -> c))
;   (c: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq) (a: Prims.int)
;   (b: FStar.IntegerIntervals.not_less_than a)
;   (expr: (_: FStar.IntegerIntervals.ifrom_ito a b -> c){b - a << b - a})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.IntegerIntervals.interval_condition a (b + 1) a /\
;   (forall (any_result: Prims.int).
;       a == any_result ==>
;       (b > a - 1 ==> FStar.IntegerIntervals.interval_condition a (b + 1) b) /\
;       (forall (any_result: FStar.IntegerIntervals.not_less_than a).
;           b == any_result ==>
;           (forall (any_result:
;               (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size a b)
;                   -> c)).
;               FStar.Seq.Permutation.init_func_from_expr expr a b == any_result ==>
;               (forall (i: Prims.int).
;                   i >= 0 /\ i < FStar.IntegerIntervals.closed_interval_size a b ==>
;                   FStar.IntegerIntervals.interval_condition 0
;                     (FStar.IntegerIntervals.closed_interval_size a b)
;                     i))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_equals_seq_foldm’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,0-92,47); use=FStar.Algebra.CommMonoid.Fold.fst(60,0-92,47)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1500))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1500 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___1500 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___1500))
       (HasType @x6 (Tm_type uu___1500))
       (HasType @x7 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1500 @x6))
       (HasType @x8 (FStar.Algebra.CommMonoid.Equiv.cm uu___1500 @x6 @x7))
       (HasType @x9 Prims.int)
       (HasType @x10 (FStar.IntegerIntervals.not_less_than @x9))
       (HasType @x11 (Tm_refine_bde55fac2cbef43a5faa6b67c5378240 uu___1500 @x10 @x9 @x4 @x3 @x6))
       (HasType @x12 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
      (and
       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,65-87,66)
       (or
        label_1
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
        (BoxBool_proj_0
         (FStar.IntegerIntervals.interval_condition @x9 (Prims.op_Addition @x10 (BoxInt 1)) @x9)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
       (forall ((@x13 Term))
        (! (implies
          (and
           (HasType @x13 Prims.int)
           ;; def=FStar.Seq.Permutation.fsti(115,25-115,26); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
           (= @x9 @x13))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
          (and
           (implies
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
            (> (BoxInt_proj_0 @x10) (BoxInt_proj_0 (Prims.op_Subtraction @x9 (BoxInt 1))))
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(87,67-87,68)
            (or
             label_2
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
             (BoxBool_proj_0
              (FStar.IntegerIntervals.interval_condition
               @x9
               (Prims.op_Addition @x10 (BoxInt 1))
               @x10))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
           (forall ((@x14 Term))
            (! (implies
              (and
               (HasType @x14 (FStar.IntegerIntervals.not_less_than @x9))
               ;; def=FStar.Seq.Permutation.fsti(116,25-116,26); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
               (= @x10 @x14))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
              (forall ((@x15 Term))
               (! (implies
                 (and
                  (HasType @x15 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x9 @x10 @x6 uu___1500))
                  ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Seq.Permutation.init_func_from_expr@tok uu___1500) @x6)
                        @x9)
                       @x10)
                      @x11)
                     @x9)
                    @x10)
                   @x15))
                 ;; def=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                 (forall ((@x16 Term))
                  (! (implies
                    (and
                     (HasType @x16 Prims.int)
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                     (>= (BoxInt_proj_0 @x16) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                     (<
                      (BoxInt_proj_0 @x16)
                      (BoxInt_proj_0 (FStar.IntegerIntervals.closed_interval_size @x9 @x10))))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                    (or
                     label_3
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(60,8-60,29)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       (BoxInt 0)
                       (FStar.IntegerIntervals.closed_interval_size @x9 @x10)
                       @x16))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_equals_seq_foldm, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2))
     (and
      ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2)))
    :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; b2t def
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (= (Valid (Prims.b2t @x0)) (BoxBool_proj_0 @x0)) :pattern ((Prims.b2t @x0)) :qid b2t_def))
  :named b2t_def))
; b2t typing
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.b2t @x0) Prims.prop))
    :pattern ((Prims.b2t @x0))
    :qid b2t_typing))
  :named b2t_typing))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; free var typing
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! ;; def=Prims.fst(160,11-160,14); use=Prims.fst(160,11-160,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType (Prims.eq2 @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid typing_Prims.eq2))
  :named typing_Prims.eq2))
; free var typing
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,11-264,19); use=Prims.fst(264,11-264,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Forall @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Forall @u0 @x1 @x2))
    :qid typing_Prims.l_Forall))
  :named typing_Prims.l_Forall))
; free var typing
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_and @x0 @x1) Prims.prop))
    :pattern ((Prims.l_and @x0 @x1))
    :qid typing_Prims.l_and))
  :named typing_Prims.l_and))
(push) ;; push{1
; universe local constant
(declare-fun uu___197 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; i: under (closed_interval_size m0 mk) -> Prims.GTot prop
(declare-fun Tm_arrow_00e0f23ca85da9d2e37687934737f407 (Term Term) Term)
; kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fsti(102,29-102,67)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fsti(102,29-102,67)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fsti(102,29-102,67)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fsti(102,29-102,67)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
(declare-fun Tm_abs_eb009fc309a7a3a49e140cb7c417032f (Term Term Universe Term Term Term Term) Term)
; typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1))
    :pattern ((Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
  :named typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
; interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Prims.eq2
      @u3
      @x4
      (ApplyTT @x5 (Prims.op_Addition @x0 @x1))
      (ApplyTT @x6 (Prims.op_Addition @x0 @x7))))
    :pattern ((ApplyTT (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
  :named interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
       (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6)))
     ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
     (forall ((@x7 Term))
      (! (implies
        (HasType
         @x7
         (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1)))
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52)
        (= (ApplyTT @x4 (Prims.op_Addition @x7 @x0)) (ApplyTT @x5 (Prims.op_Addition @x7 @x6))))
       :qid l_quant_interp_191812a8d01d0d49a71def2858f4aaef.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
        (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_191812a8d01d0d49a71def2858f4aaef))
  :named l_quant_interp_191812a8d01d0d49a71def2858f4aaef))
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (m0: Prims.int)
;   (mk: FStar.IntegerIntervals.not_less_than m0)
;   (expr1: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c))
;   (n0: Prims.int)
;   (nk: FStar.IntegerIntervals.not_less_than n0)
;   (expr2: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c)).
;   (mk - m0 = nk - n0 ==>
;     (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;         FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;         (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;             return_val == i + m0 ==>
;             (forall (any_result: c).
;                 expr1 (i + m0) == any_result ==>
;                 FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0))))) /\
;   (forall (any_result: Prims.prop).
;       (mk - m0 = nk - n0) /\
;       (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;           expr1 (i + m0) == expr2 (i + n0)) ==
;       any_result ==>
;       mk - m0 = nk - n0 ==>
;       (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;           FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;           (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;               return_val == i + m0 ==>
;               (forall (any_result: c).
;                   expr1 (i + m0) == any_result ==>
;                   FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(96,0-104,62); use=FStar.Algebra.CommMonoid.Fold.fsti(96,0-104,62)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___197))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___197 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___197 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___197))
       (HasType @x6 Prims.int)
       (HasType @x7 (FStar.IntegerIntervals.not_less_than @x6))
       (HasType @x8 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x6 @x7 @x0 uu___197)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(96,38-104,62)
      (and
       (implies
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40)
        (= (Prims.op_Subtraction @x4 @x3) (Prims.op_Subtraction @x7 @x6))
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,20-103,54); use=FStar.Algebra.CommMonoid.Fold.fsti(101,20-103,54)
        (forall ((@x9 Term))
         (! (implies
           (HasType
            @x9
            (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
           (and
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(103,30-103,36)
            (or
             label_1
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(103,30-103,36)
             (BoxBool_proj_0
              (FStar.IntegerIntervals.interval_condition
               @x3
               (Prims.op_Addition @x4 (BoxInt 1))
               (Prims.op_Addition @x9 @x3))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
            (forall ((@x10 Term))
             (! (implies
               (and
                (HasType @x10 (FStar.IntegerIntervals.ifrom_ito @x3 @x4))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
                (= @x10 (Prims.op_Addition @x9 @x3)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType @x11 @x0)
                   ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53)
                   (= (ApplyTT @x5 (Prims.op_Addition @x9 @x3)) @x11))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(103,46-103,52)
                  (or
                   label_2
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(103,46-103,52)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     @x6
                     (Prims.op_Addition @x7 (BoxInt 1))
                     (Prims.op_Addition @x9 @x6)))))
                 :qid @query.3)))
              :qid @query.2))))
          :qid @query.1)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(96,38-104,62)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Algebra.CommMonoid.Fold.fsti(96,38-104,62)
           (=
            (Prims.l_and
             (Prims.b2t
              (Prims.op_Equality
               Prims.int
               (Prims.op_Subtraction @x4 @x3)
               (Prims.op_Subtraction @x7 @x6)))
             (Prims.l_Forall
              U_zero
              (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4))
              (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x3 @x4 uu___197 @x0 @x5 @x8 @x6)))
            @x9)
           ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
           (= (Prims.op_Subtraction @x4 @x3) (Prims.op_Subtraction @x7 @x6)))
          ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,4-101,9); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
          (forall ((@x10 Term))
           (! (implies
             (HasType
              @x10
              (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
             (and
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(101,4-101,9)
              (or
               label_3
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
               (BoxBool_proj_0
                (FStar.IntegerIntervals.interval_condition
                 @x3
                 (Prims.op_Addition @x4 (BoxInt 1))
                 (Prims.op_Addition @x10 @x3))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
              (forall ((@x11 Term))
               (! (implies
                 (and
                  (HasType @x11 (FStar.IntegerIntervals.ifrom_ito @x3 @x4))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
                  (= @x11 (Prims.op_Addition @x10 @x3)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
                 (forall ((@x12 Term))
                  (! (implies
                    (and
                     (HasType @x12 @x0)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
                     (= (ApplyTT @x5 (Prims.op_Addition @x10 @x3)) @x12))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(101,4-101,9)
                    (or
                     label_4
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       @x6
                       (Prims.op_Addition @x7 (BoxInt 1))
                       (Prims.op_Addition @x10 @x6)))))
                   :qid @query.7)))
                :qid @query.6))))
            :qid @query.5)))
         :qid @query.4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1217 () Universe)
; c : Type (Type)
(declare-fun x_1bc8b63856867dc736437f6620d44e24_1 () Term)
; binder_x_1bc8b63856867dc736437f6620d44e24_1
;;; Fact-ids: 
(assert
 (! (HasType x_1bc8b63856867dc736437f6620d44e24_1 (Tm_type uu___1217))
  :named binder_x_1bc8b63856867dc736437f6620d44e24_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_388f8b63da8be1f15f7c2ea7a957fdd2_2 () Term)
; binder_x_388f8b63da8be1f15f7c2ea7a957fdd2_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_388f8b63da8be1f15f7c2ea7a957fdd2_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___1217 x_1bc8b63856867dc736437f6620d44e24_1))
  :named binder_x_388f8b63da8be1f15f7c2ea7a957fdd2_2))
; cm : FStar.Algebra.CommMonoid.Equiv.cm c eq (FStar.Algebra.CommMonoid.Equiv.cm c eq)
(declare-fun x_38c0fce380f25e37f6a140c9f026f7f7_3 () Term)
; binder_x_38c0fce380f25e37f6a140c9f026f7f7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_38c0fce380f25e37f6a140c9f026f7f7_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___1217
    x_1bc8b63856867dc736437f6620d44e24_1
    x_388f8b63da8be1f15f7c2ea7a957fdd2_2))
  :named binder_x_38c0fce380f25e37f6a140c9f026f7f7_3))
; m0 : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_4 () Term)
; binder_x_ae567c2fb75be05905677af440075565_4
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_4 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_4))
; mk : FStar.IntegerIntervals.not_less_than m0 (FStar.IntegerIntervals.not_less_than m0)
(declare-fun x_64adf08d2b2db30b4ad332da089b0fde_5 () Term)
; binder_x_64adf08d2b2db30b4ad332da089b0fde_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_64adf08d2b2db30b4ad332da089b0fde_5
   (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
  :named binder_x_64adf08d2b2db30b4ad332da089b0fde_5))
; expr1 : _: FStar.IntegerIntervals.ifrom_ito m0 mk -> c (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c)
(declare-fun x_f4f3a3683ba8f55419f0135f54e97b84_6 () Term)
; _: ifrom_ito m0 mk -> c
(declare-fun Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 (Universe) Term)
; kinding_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-97,59); use=FStar.Algebra.CommMonoid.Fold.fst(97,44-97,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
  :named kinding_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-97,59); use=FStar.Algebra.CommMonoid.Fold.fst(97,44-97,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
; interpretation_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-97,59); use=FStar.Algebra.CommMonoid.Fold.fst(97,44-97,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-97,59); use=FStar.Algebra.CommMonoid.Fold.fst(97,44-97,64)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5))
         (HasType (ApplyTT @x0 @x2) x_1bc8b63856867dc736437f6620d44e24_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58))
; binder_x_f4f3a3683ba8f55419f0135f54e97b84_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_f4f3a3683ba8f55419f0135f54e97b84_6
   (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 uu___1217))
  :named binder_x_f4f3a3683ba8f55419f0135f54e97b84_6))
; n0 : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_7 () Term)
; binder_x_ae567c2fb75be05905677af440075565_7
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_7 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_7))
; nk : FStar.IntegerIntervals.not_less_than n0 (FStar.IntegerIntervals.not_less_than n0)
(declare-fun x_542ae837e29cce06af7feab4f366c1fd_8 () Term)
; binder_x_542ae837e29cce06af7feab4f366c1fd_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_542ae837e29cce06af7feab4f366c1fd_8
   (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_7))
  :named binder_x_542ae837e29cce06af7feab4f366c1fd_8))
; expr2 : _: FStar.IntegerIntervals.ifrom_ito n0 nk -> c (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c)
(declare-fun x_fab0925791925c67fb5861b06251dc99_9 () Term)
; _: ifrom_ito n0 nk -> c
(declare-fun Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec (Universe) Term)
; kinding_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-98,59); use=FStar.Algebra.CommMonoid.Fold.fst(98,44-98,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
  :named kinding_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-98,59); use=FStar.Algebra.CommMonoid.Fold.fst(98,44-98,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u2)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
; interpretation_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-98,59); use=FStar.Algebra.CommMonoid.Fold.fst(98,44-98,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,39-98,59); use=FStar.Algebra.CommMonoid.Fold.fst(98,44-98,64)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.IntegerIntervals.ifrom_ito
           x_ae567c2fb75be05905677af440075565_7
           x_542ae837e29cce06af7feab4f366c1fd_8))
         (HasType (ApplyTT @x0 @x2) x_1bc8b63856867dc736437f6620d44e24_1))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec @u1)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec))
; binder_x_fab0925791925c67fb5861b06251dc99_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_fab0925791925c67fb5861b06251dc99_9
   (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec uu___1217))
  :named binder_x_fab0925791925c67fb5861b06251dc99_9))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma
 (Universe Term Term Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma@tok (Universe) Term)
(declare-fun label_23 () Bool)
(declare-fun label_22 () Bool)
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; i: under (closed_interval_size m0 mk) -> Prims.GTot prop
(declare-fun Tm_arrow_acbb30303699d58d392c6eee14b24a7b () Term)
; kinding_Tm_arrow_acbb30303699d58d392c6eee14b24a7b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_acbb30303699d58d392c6eee14b24a7b (Tm_type U_zero))
  :named kinding_Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,31-100,65); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_acbb30303699d58d392c6eee14b24a7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
; interpretation_Tm_arrow_acbb30303699d58d392c6eee14b24a7b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,31-100,65); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_acbb30303699d58d392c6eee14b24a7b)
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,31-100,65); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.IntegerIntervals.under
           (FStar.IntegerIntervals.closed_interval_size
            x_ae567c2fb75be05905677af440075565_4
            x_64adf08d2b2db30b4ad332da089b0fde_5)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_acbb30303699d58d392c6eee14b24a7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_acbb30303699d58d392c6eee14b24a7b))
(declare-fun Tm_abs_867571ffb9408b53719d788d065e1b6e (Universe) Term)
; typing_Tm_abs_867571ffb9408b53719d788d065e1b6e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,20-101,53); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_867571ffb9408b53719d788d065e1b6e @u0)
     Tm_arrow_acbb30303699d58d392c6eee14b24a7b)
    :pattern ((Tm_abs_867571ffb9408b53719d788d065e1b6e @u0))
    :qid typing_Tm_abs_867571ffb9408b53719d788d065e1b6e))
  :named typing_Tm_abs_867571ffb9408b53719d788d065e1b6e))
; interpretation_Tm_abs_867571ffb9408b53719d788d065e1b6e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,20-101,53); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_867571ffb9408b53719d788d065e1b6e @u1) @x0)
     (Prims.eq2
      @u1
      x_1bc8b63856867dc736437f6620d44e24_1
      (ApplyTT
       x_f4f3a3683ba8f55419f0135f54e97b84_6
       (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_4))
      (ApplyTT
       x_fab0925791925c67fb5861b06251dc99_9
       (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_7))))
    :pattern ((ApplyTT (Tm_abs_867571ffb9408b53719d788d065e1b6e @u1) @x0))
    :qid interpretation_Tm_abs_867571ffb9408b53719d788d065e1b6e))
  :named interpretation_Tm_abs_867571ffb9408b53719d788d065e1b6e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,20-101,53); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under
        (FStar.IntegerIntervals.closed_interval_size
         x_ae567c2fb75be05905677af440075565_4
         x_64adf08d2b2db30b4ad332da089b0fde_5))
       (Tm_abs_867571ffb9408b53719d788d065e1b6e @u0)))
     ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,20-101,53); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
     (forall ((@x1 Term))
      (! (implies
        (HasType
         @x1
         (FStar.IntegerIntervals.under
          (FStar.IntegerIntervals.closed_interval_size
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5)))
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(101,24-101,52); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (=
         (ApplyTT
          x_f4f3a3683ba8f55419f0135f54e97b84_6
          (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_4))
         (ApplyTT
          x_fab0925791925c67fb5861b06251dc99_9
          (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_7))))
       :qid l_quant_interp_97c77b71bd84b3dae87d81682aa67d37.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under
         (FStar.IntegerIntervals.closed_interval_size
          x_ae567c2fb75be05905677af440075565_4
          x_64adf08d2b2db30b4ad332da089b0fde_5))
        (Tm_abs_867571ffb9408b53719d788d065e1b6e @u0))))
    :qid l_quant_interp_97c77b71bd84b3dae87d81682aa67d37))
  :named l_quant_interp_97c77b71bd84b3dae87d81682aa67d37))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_484a67f5a982592a975fb1cb50ee4a0d))
  :named @kick_partial_app_484a67f5a982592a975fb1cb50ee4a0d))
; Encoding query formula : (mk - m0 = nk - n0 ==>
;   (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;       FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;       (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;           return_val == i + m0 ==>
;           (forall (any_result: c).
;               expr1 (i + m0) == any_result ==>
;               FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0))))) /\
; (forall (any_result: Prims.prop).
;     (mk - m0 = nk - n0) /\
;     (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;         expr1 (i + m0) == expr2 (i + n0)) ==
;     any_result ==>
;     mk - m0 = nk - n0 ==>
;     (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;         FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;         (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;             return_val == i + m0 ==>
;             (forall (any_result: c).
;                 expr1 (i + m0) == any_result ==>
;                 FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     mk - m0 = nk - n0 /\
;     (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;         expr1 (i + m0) == expr2 (i + n0)) /\
;     (forall (pure_result: Prims.unit).
;         FStar.Algebra.CommMonoid.Fold.fold cm m0 mk expr1 ==
;         FStar.Algebra.CommMonoid.Fold.fold cm n0 nk expr2 ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         ((mk > m0 && nk > n0) == true ==>
;           mk - 1 > m0 - 1 /\
;           (forall (return_val: FStar.IntegerIntervals.not_less_than m0).
;               return_val == mk - 1 ==>
;               (forall (t: Prims.int).
;                   FStar.IntegerIntervals.interval_condition m0 (mk - 1 + 1) t ==>
;                   FStar.IntegerIntervals.interval_condition m0 (mk + 1) t) /\
;               (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c)).
;                   expr1 == any_result ==>
;                   nk - 1 > n0 - 1 /\
;                   (forall (return_val: FStar.IntegerIntervals.not_less_than n0).
;                       return_val == nk - 1 ==>
;                       (forall (t: Prims.int).
;                           FStar.IntegerIntervals.interval_condition n0 (nk - 1 + 1) t ==>
;                           FStar.IntegerIntervals.interval_condition n0 (nk + 1) t) /\
;                       mk - 1 - m0 << mk - m0 /\
;                       (forall (any_result: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c)).
;                           expr2 == any_result ==>
;                           mk - 1 - m0 = nk - 1 - n0 /\
;                           (forall (i:
;                               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size
;                                     m0
;                                     (mk - 1))).
;                               expr1 (i + m0) == expr2 (i + n0)) /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.Algebra.CommMonoid.Fold.fold cm m0 (mk - 1) expr1 ==
;                               FStar.Algebra.CommMonoid.Fold.fold cm n0 (nk - 1) expr2 ==>
;                               FStar.IntegerIntervals.interval_condition m0 (mk + 1) (mk - m0 + m0) /\
;                               (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;                                   return_val == mk - m0 + m0 ==>
;                                   (forall (any_result: c).
;                                       expr1 (mk - m0 + m0) == any_result ==>
;                                       FStar.IntegerIntervals.interval_condition n0
;                                         (nk + 1)
;                                         (nk - n0 + n0) /\
;                                       (forall (return_val: FStar.IntegerIntervals.ifrom_ito n0 nk).
;                                           return_val == nk - n0 + n0 ==>
;                                           (forall (any_result: c).
;                                               expr2 (nk - n0 + n0) == any_result ==>
;                                               (forall (any_result: Prims.prop).
;                                                   expr1 (mk - m0 + m0) == expr2 (nk - n0 + n0) ==
;                                                   any_result ==>
;                                                   expr1 (mk - m0 + m0) == expr2 (nk - n0 + n0) /\
;                                                   (forall (pure_result: Prims.unit).
;                                                       expr1 (mk - m0 + m0) == expr2 (nk - n0 + n0) ==>
;                                                       k pure_result)))))))))))) /\
;         (~((mk > m0 && nk > n0) = true) ==>
;           (forall (b: Prims.bool).
;               (mk > m0 && nk > n0) == b ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                   (mk = m0 == true ==>
;                     FStar.IntegerIntervals.interval_condition m0 (mk + 1) m0 /\
;                     (forall (any_result: Prims.int).
;                         m0 == any_result ==>
;                         (forall (any_result: c).
;                             expr1 m0 == any_result ==>
;                             (forall (pure_result: Prims.unit).
;                                 eq.eq (expr1 m0) (expr1 m0) ==>
;                                 FStar.IntegerIntervals.interval_condition m0 (mk + 1) (0 + m0) /\
;                                 (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;                                     return_val == 0 + m0 ==>
;                                     (forall (any_result: c).
;                                         expr1 (0 + m0) == any_result ==>
;                                         FStar.IntegerIntervals.interval_condition n0
;                                           (nk + 1)
;                                           (0 + n0) /\
;                                         (forall (return_val: FStar.IntegerIntervals.ifrom_ito n0 nk)
;                                           .
;                                             return_val == 0 + n0 ==>
;                                             (forall (any_result: c).
;                                                 expr2 (0 + n0) == any_result ==>
;                                                 (forall (any_result: Prims.prop).
;                                                     expr1 (0 + m0) == expr2 (0 + n0) == any_result ==>
;                                                     expr1 (0 + m0) == expr2 (0 + n0) /\
;                                                     (forall (pure_result: Prims.unit).
;                                                         expr1 (0 + m0) == expr2 (0 + n0) ==>
;                                                         FStar.IntegerIntervals.interval_condition m0
;                                                           (mk + 1)
;                                                           m0 /\
;                                                         (forall (any_result: Prims.int).
;                                                             m0 == any_result ==>
;                                                             (forall (any_result: c).
;                                                                 expr1 m0 == any_result ==>
;                                                                 FStar.IntegerIntervals.interval_condition
;                                                                   n0
;                                                                   (nk + 1)
;                                                                   n0 /\
;                                                                 (forall (any_result: Prims.int).
;                                                                     n0 == any_result ==>
;                                                                     (forall (any_result: c).
;                                                                         expr2 n0 == any_result ==>
;                                                                         (forall (any_result:
;                                                                             Prims.prop).
;                                                                             expr1 m0 == expr2 n0 ==
;                                                                             any_result ==>
;                                                                             expr1 m0 == expr2 n0 /\
;                                                                             (forall (pure_result:
;                                                                                 Prims.unit).
;                                                                                 expr1 m0 == expr2 n0 ==>
;                                                                                 k pure_result)))))))
;                                                 ))))))))) /\
;                   (~(mk = m0 = true) ==>
;                     (forall (b: Prims.bool).
;                         mk = m0 == b ==> (forall (any_result: Prims.unit). k any_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_offset_irrelevance_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
   (and
    (implies
     ;; def=FStar.Algebra.CommMonoid.Fold.fst(99,21-99,40); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
     (=
      (Prims.op_Subtraction
       x_64adf08d2b2db30b4ad332da089b0fde_5
       x_ae567c2fb75be05905677af440075565_4)
      (Prims.op_Subtraction
       x_542ae837e29cce06af7feab4f366c1fd_8
       x_ae567c2fb75be05905677af440075565_7))
     ;; def=FStar.Algebra.CommMonoid.Fold.fst(99,20-101,54); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
     (forall ((@x0 Term))
      (! (implies
        (HasType
         @x0
         (FStar.IntegerIntervals.under
          (FStar.IntegerIntervals.closed_interval_size
           x_ae567c2fb75be05905677af440075565_4
           x_64adf08d2b2db30b4ad332da089b0fde_5)))
        ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (and
         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(101,30-101,36)
         (or
          label_1
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
          (BoxBool_proj_0
           (FStar.IntegerIntervals.interval_condition
            x_ae567c2fb75be05905677af440075565_4
            (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
            (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_4))))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
         (forall ((@x1 Term))
          (! (implies
            (and
             (HasType
              @x1
              (FStar.IntegerIntervals.ifrom_ito
               x_ae567c2fb75be05905677af440075565_4
               x_64adf08d2b2db30b4ad332da089b0fde_5))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
             (= @x1 (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_4)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 x_1bc8b63856867dc736437f6620d44e24_1)
                ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                (=
                 (ApplyTT
                  x_f4f3a3683ba8f55419f0135f54e97b84_6
                  (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_4))
                 @x2))
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(101,46-101,52)
               (or
                label_2
                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                (BoxBool_proj_0
                 (FStar.IntegerIntervals.interval_condition
                  x_ae567c2fb75be05905677af440075565_7
                  (Prims.op_Addition x_542ae837e29cce06af7feab4f366c1fd_8 (BoxInt 1))
                  (Prims.op_Addition @x0 x_ae567c2fb75be05905677af440075565_7)))))
              :qid @query.2)))
           :qid @query.1))))
       :qid @query)))
    ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.prop)
        ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (=
         (Prims.l_and
          (Prims.b2t
           (Prims.op_Equality
            Prims.int
            (Prims.op_Subtraction
             x_64adf08d2b2db30b4ad332da089b0fde_5
             x_ae567c2fb75be05905677af440075565_4)
            (Prims.op_Subtraction
             x_542ae837e29cce06af7feab4f366c1fd_8
             x_ae567c2fb75be05905677af440075565_7)))
          (Prims.l_Forall
           U_zero
           (FStar.IntegerIntervals.under
            (FStar.IntegerIntervals.closed_interval_size
             x_ae567c2fb75be05905677af440075565_4
             x_64adf08d2b2db30b4ad332da089b0fde_5))
           (Tm_abs_867571ffb9408b53719d788d065e1b6e uu___1217)))
         @x0)
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(99,21-99,40); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (=
         (Prims.op_Subtraction
          x_64adf08d2b2db30b4ad332da089b0fde_5
          x_ae567c2fb75be05905677af440075565_4)
         (Prims.op_Subtraction
          x_542ae837e29cce06af7feab4f366c1fd_8
          x_ae567c2fb75be05905677af440075565_7)))
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(99,4-99,9); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
       (forall ((@x1 Term))
        (! (implies
          (HasType
           @x1
           (FStar.IntegerIntervals.under
            (FStar.IntegerIntervals.closed_interval_size
             x_ae567c2fb75be05905677af440075565_4
             x_64adf08d2b2db30b4ad332da089b0fde_5)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
          (and
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(99,4-99,9)
           (or
            label_3
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (BoxBool_proj_0
             (FStar.IntegerIntervals.interval_condition
              x_ae567c2fb75be05905677af440075565_4
              (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
              (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_4))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.IntegerIntervals.ifrom_ito
                 x_ae567c2fb75be05905677af440075565_4
                 x_64adf08d2b2db30b4ad332da089b0fde_5))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
               (= @x2 (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_4)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 x_1bc8b63856867dc736437f6620d44e24_1)
                  ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                  (=
                   (ApplyTT
                    x_f4f3a3683ba8f55419f0135f54e97b84_6
                    (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_4))
                   @x3))
                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(99,4-99,9)
                 (or
                  label_4
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                  (BoxBool_proj_0
                   (FStar.IntegerIntervals.interval_condition
                    x_ae567c2fb75be05905677af440075565_7
                    (Prims.op_Addition x_542ae837e29cce06af7feab4f366c1fd_8 (BoxInt 1))
                    (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_7)))))
                :qid @query.6)))
             :qid @query.5))))
         :qid @query.4)))
      :qid @query.3))
    ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(99,21-99,40); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (=
         (Prims.op_Subtraction
          x_64adf08d2b2db30b4ad332da089b0fde_5
          x_ae567c2fb75be05905677af440075565_4)
         (Prims.op_Subtraction
          x_542ae837e29cce06af7feab4f366c1fd_8
          x_ae567c2fb75be05905677af440075565_7))
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(100,20-101,53); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (forall ((@x1 Term))
         (! (implies
           (HasType
            @x1
            (FStar.IntegerIntervals.under
             (FStar.IntegerIntervals.closed_interval_size
              x_ae567c2fb75be05905677af440075565_4
              x_64adf08d2b2db30b4ad332da089b0fde_5)))
           ;; def=FStar.Algebra.CommMonoid.Fold.fst(101,24-101,52); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
           (=
            (ApplyTT
             x_f4f3a3683ba8f55419f0135f54e97b84_6
             (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_4))
            (ApplyTT
             x_fab0925791925c67fb5861b06251dc99_9
             (Prims.op_Addition @x1 x_ae567c2fb75be05905677af440075565_7))))
          :qid @query.8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_5 (HasType @x1 Prims.unit))
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(102,19-102,61); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (or
             label_6
             ;; def=FStar.Algebra.CommMonoid.Fold.fst(102,19-102,61); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
             (=
              (FStar.Algebra.CommMonoid.Fold.fold
               uu___1217
               x_1bc8b63856867dc736437f6620d44e24_1
               x_388f8b63da8be1f15f7c2ea7a957fdd2_2
               x_38c0fce380f25e37f6a140c9f026f7f7_3
               x_ae567c2fb75be05905677af440075565_4
               x_64adf08d2b2db30b4ad332da089b0fde_5
               x_f4f3a3683ba8f55419f0135f54e97b84_6)
              (FStar.Algebra.CommMonoid.Fold.fold
               uu___1217
               x_1bc8b63856867dc736437f6620d44e24_1
               x_388f8b63da8be1f15f7c2ea7a957fdd2_2
               x_38c0fce380f25e37f6a140c9f026f7f7_3
               x_ae567c2fb75be05905677af440075565_7
               x_542ae837e29cce06af7feab4f366c1fd_8
               x_fab0925791925c67fb5861b06251dc99_9))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
             (ApplyTT @x0 @x1)))
          :qid @query.9)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.11)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
          (and
           (implies
            ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,5-104,21); use=FStar.Algebra.CommMonoid.Fold.fst(104,5-104,21)
            (=
             (Prims.op_AmpAmp
              (Prims.op_GreaterThan
               x_64adf08d2b2db30b4ad332da089b0fde_5
               x_ae567c2fb75be05905677af440075565_4)
              (Prims.op_GreaterThan
               x_542ae837e29cce06af7feab4f366c1fd_8
               x_ae567c2fb75be05905677af440075565_7))
             (BoxBool true))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (and
             ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(105,42-105,48)
             (or
              label_7
              ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(105,42-105,48)
              (>
               (BoxInt_proj_0 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1)))
               (BoxInt_proj_0 (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_4 (BoxInt 1)))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType
                  @x2
                  (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_4))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                 (= @x2 (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                (and
                 ;; def=FStar.Algebra.CommMonoid.Fold.fst(105,49-105,54); use=FStar.Algebra.CommMonoid.Fold.fst(105,49-105,54)
                 (forall ((@x3 Term))
                  (! (implies
                    (and
                     (HasType @x3 Prims.int)
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,49-105,54)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       x_ae567c2fb75be05905677af440075565_4
                       (Prims.op_Addition
                        (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                        (BoxInt 1))
                       @x3)))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,49-105,54)
                    (or
                     label_8
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,49-105,54)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       x_ae567c2fb75be05905677af440075565_4
                       (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                       @x3))))
                   :qid @query.13))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                 (forall ((@x3 Term))
                  (! (implies
                    (and
                     (HasType @x3 (Tm_arrow_cf3f75281ef6709c1ee508a04a57ea58 uu___1217))
                     ;; def=FStar.Algebra.CommMonoid.Fold.fsti(98,35-98,40); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                     (= x_f4f3a3683ba8f55419f0135f54e97b84_6 @x3))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                    (and
                     ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(105,58-105,64)
                     (or
                      label_9
                      ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(105,58-105,64)
                      (>
                       (BoxInt_proj_0
                        (Prims.op_Subtraction x_542ae837e29cce06af7feab4f366c1fd_8 (BoxInt 1)))
                       (BoxInt_proj_0
                        (Prims.op_Subtraction x_ae567c2fb75be05905677af440075565_7 (BoxInt 1)))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                     (forall ((@x4 Term))
                      (! (implies
                        (and
                         (HasType
                          @x4
                          (FStar.IntegerIntervals.not_less_than x_ae567c2fb75be05905677af440075565_7))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                         (=
                          @x4
                          (Prims.op_Subtraction x_542ae837e29cce06af7feab4f366c1fd_8 (BoxInt 1))))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                        (and
                         ;; def=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                         (forall ((@x5 Term))
                          (! (implies
                            (and
                             (HasType @x5 Prims.int)
                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                             (BoxBool_proj_0
                              (FStar.IntegerIntervals.interval_condition
                               x_ae567c2fb75be05905677af440075565_7
                               (Prims.op_Addition
                                (Prims.op_Subtraction
                                 x_542ae837e29cce06af7feab4f366c1fd_8
                                 (BoxInt 1))
                                (BoxInt 1))
                               @x5)))
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                            (or
                             label_10
                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                             (BoxBool_proj_0
                              (FStar.IntegerIntervals.interval_condition
                               x_ae567c2fb75be05905677af440075565_7
                               (Prims.op_Addition x_542ae837e29cce06af7feab4f366c1fd_8 (BoxInt 1))
                               @x5))))
                           :qid @query.16))
                         ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                         (or
                          label_11
                          ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                          (Valid
                           ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(105,65-105,70)
                           (Prims.precedes
                            U_zero
                            U_zero
                            Prims.int
                            Prims.int
                            (Prims.op_Subtraction
                             (Prims.op_Subtraction x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                             x_ae567c2fb75be05905677af440075565_4)
                            (Prims.op_Subtraction
                             x_64adf08d2b2db30b4ad332da089b0fde_5
                             x_ae567c2fb75be05905677af440075565_4))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                         (forall ((@x5 Term))
                          (! (implies
                            (and
                             (HasType @x5 (Tm_arrow_6c778db6685f1b5d137f1cf9eac4ceec uu___1217))
                             ;; def=FStar.Algebra.CommMonoid.Fold.fsti(100,35-100,40); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                             (= x_fab0925791925c67fb5861b06251dc99_9 @x5))
                            ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                            (and
                             ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                             (or
                              label_12
                              ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                              (=
                               (Prims.op_Subtraction
                                (Prims.op_Subtraction
                                 x_64adf08d2b2db30b4ad332da089b0fde_5
                                 (BoxInt 1))
                                x_ae567c2fb75be05905677af440075565_4)
                               (Prims.op_Subtraction
                                (Prims.op_Subtraction
                                 x_542ae837e29cce06af7feab4f366c1fd_8
                                 (BoxInt 1))
                                x_ae567c2fb75be05905677af440075565_7)))
                             ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                             (forall ((@x6 Term))
                              (! (implies
                                (HasType
                                 @x6
                                 (FStar.IntegerIntervals.under
                                  (FStar.IntegerIntervals.closed_interval_size
                                   x_ae567c2fb75be05905677af440075565_4
                                   (Prims.op_Subtraction
                                    x_64adf08d2b2db30b4ad332da089b0fde_5
                                    (BoxInt 1)))))
                                ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                                (or
                                 label_13
                                 ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                                 (=
                                  (ApplyTT
                                   x_f4f3a3683ba8f55419f0135f54e97b84_6
                                   (Prims.op_Addition @x6 x_ae567c2fb75be05905677af440075565_4))
                                  (ApplyTT
                                   x_fab0925791925c67fb5861b06251dc99_9
                                   (Prims.op_Addition @x6 x_ae567c2fb75be05905677af440075565_7)))))
                               :qid @query.18))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                             (forall ((@x6 Term))
                              (! (implies
                                (and
                                 (HasType @x6 Prims.unit)
                                 ;; def=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61); use=FStar.Algebra.CommMonoid.Fold.fst(105,6-105,35)
                                 (=
                                  (FStar.Algebra.CommMonoid.Fold.fold
                                   uu___1217
                                   x_1bc8b63856867dc736437f6620d44e24_1
                                   x_388f8b63da8be1f15f7c2ea7a957fdd2_2
                                   x_38c0fce380f25e37f6a140c9f026f7f7_3
                                   x_ae567c2fb75be05905677af440075565_4
                                   (Prims.op_Subtraction
                                    x_64adf08d2b2db30b4ad332da089b0fde_5
                                    (BoxInt 1))
                                   x_f4f3a3683ba8f55419f0135f54e97b84_6)
                                  (FStar.Algebra.CommMonoid.Fold.fold
                                   uu___1217
                                   x_1bc8b63856867dc736437f6620d44e24_1
                                   x_388f8b63da8be1f15f7c2ea7a957fdd2_2
                                   x_38c0fce380f25e37f6a140c9f026f7f7_3
                                   x_ae567c2fb75be05905677af440075565_7
                                   (Prims.op_Subtraction
                                    x_542ae837e29cce06af7feab4f366c1fd_8
                                    (BoxInt 1))
                                   x_fab0925791925c67fb5861b06251dc99_9)))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                (and
                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(106,20-106,32)
                                 (or
                                  label_14
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(106,20-106,32)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition
                                    x_ae567c2fb75be05905677af440075565_4
                                    (Prims.op_Addition
                                     x_64adf08d2b2db30b4ad332da089b0fde_5
                                     (BoxInt 1))
                                    (Prims.op_Addition
                                     (Prims.op_Subtraction
                                      x_64adf08d2b2db30b4ad332da089b0fde_5
                                      x_ae567c2fb75be05905677af440075565_4)
                                     x_ae567c2fb75be05905677af440075565_4))))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                 (forall ((@x7 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x7
                                      (FStar.IntegerIntervals.ifrom_ito
                                       x_ae567c2fb75be05905677af440075565_4
                                       x_64adf08d2b2db30b4ad332da089b0fde_5))
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                     (=
                                      @x7
                                      (Prims.op_Addition
                                       (Prims.op_Subtraction
                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                        x_ae567c2fb75be05905677af440075565_4)
                                       x_ae567c2fb75be05905677af440075565_4)))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 x_1bc8b63856867dc736437f6620d44e24_1)
                                        ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                        (=
                                         (ApplyTT
                                          x_f4f3a3683ba8f55419f0135f54e97b84_6
                                          (Prims.op_Addition
                                           (Prims.op_Subtraction
                                            x_64adf08d2b2db30b4ad332da089b0fde_5
                                            x_ae567c2fb75be05905677af440075565_4)
                                           x_ae567c2fb75be05905677af440075565_4))
                                         @x8))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                       (and
                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(106,42-106,54)
                                        (or
                                         label_15
                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(106,42-106,54)
                                         (BoxBool_proj_0
                                          (FStar.IntegerIntervals.interval_condition
                                           x_ae567c2fb75be05905677af440075565_7
                                           (Prims.op_Addition
                                            x_542ae837e29cce06af7feab4f366c1fd_8
                                            (BoxInt 1))
                                           (Prims.op_Addition
                                            (Prims.op_Subtraction
                                             x_542ae837e29cce06af7feab4f366c1fd_8
                                             x_ae567c2fb75be05905677af440075565_7)
                                            x_ae567c2fb75be05905677af440075565_7))))
                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                        (forall ((@x9 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x9
                                             (FStar.IntegerIntervals.ifrom_ito
                                              x_ae567c2fb75be05905677af440075565_7
                                              x_542ae837e29cce06af7feab4f366c1fd_8))
                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                            (=
                                             @x9
                                             (Prims.op_Addition
                                              (Prims.op_Subtraction
                                               x_542ae837e29cce06af7feab4f366c1fd_8
                                               x_ae567c2fb75be05905677af440075565_7)
                                              x_ae567c2fb75be05905677af440075565_7)))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                           (forall ((@x10 Term))
                                            (! (implies
                                              (and
                                               (HasType @x10 x_1bc8b63856867dc736437f6620d44e24_1)
                                               ;; def=Prims.fst(160,48-160,49); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                               (=
                                                (ApplyTT
                                                 x_fab0925791925c67fb5861b06251dc99_9
                                                 (Prims.op_Addition
                                                  (Prims.op_Subtraction
                                                   x_542ae837e29cce06af7feab4f366c1fd_8
                                                   x_ae567c2fb75be05905677af440075565_7)
                                                  x_ae567c2fb75be05905677af440075565_7))
                                                @x10))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                              (forall ((@x11 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x11 Prims.prop)
                                                  ;; def=Prims.fst(620,13-620,14); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                  (=
                                                   (Prims.eq2
                                                    uu___1217
                                                    x_1bc8b63856867dc736437f6620d44e24_1
                                                    (ApplyTT
                                                     x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                     (Prims.op_Addition
                                                      (Prims.op_Subtraction
                                                       x_64adf08d2b2db30b4ad332da089b0fde_5
                                                       x_ae567c2fb75be05905677af440075565_4)
                                                      x_ae567c2fb75be05905677af440075565_4))
                                                    (ApplyTT
                                                     x_fab0925791925c67fb5861b06251dc99_9
                                                     (Prims.op_Addition
                                                      (Prims.op_Subtraction
                                                       x_542ae837e29cce06af7feab4f366c1fd_8
                                                       x_ae567c2fb75be05905677af440075565_7)
                                                      x_ae567c2fb75be05905677af440075565_7)))
                                                   @x11))
                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                 (and
                                                  ;; def=FStar.Algebra.CommMonoid.Fold.fst(106,13-106,55); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                  (or
                                                   label_16
                                                   ;; def=FStar.Algebra.CommMonoid.Fold.fst(106,13-106,55); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                   (=
                                                    (ApplyTT
                                                     x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                     (Prims.op_Addition
                                                      (Prims.op_Subtraction
                                                       x_64adf08d2b2db30b4ad332da089b0fde_5
                                                       x_ae567c2fb75be05905677af440075565_4)
                                                      x_ae567c2fb75be05905677af440075565_4))
                                                    (ApplyTT
                                                     x_fab0925791925c67fb5861b06251dc99_9
                                                     (Prims.op_Addition
                                                      (Prims.op_Subtraction
                                                       x_542ae837e29cce06af7feab4f366c1fd_8
                                                       x_ae567c2fb75be05905677af440075565_7)
                                                      x_ae567c2fb75be05905677af440075565_7))))
                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                  (forall ((@x12 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x12 Prims.unit)
                                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(106,13-106,55); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                      (=
                                                       (ApplyTT
                                                        x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                        (Prims.op_Addition
                                                         (Prims.op_Subtraction
                                                          x_64adf08d2b2db30b4ad332da089b0fde_5
                                                          x_ae567c2fb75be05905677af440075565_4)
                                                         x_ae567c2fb75be05905677af440075565_4))
                                                       (ApplyTT
                                                        x_fab0925791925c67fb5861b06251dc99_9
                                                        (Prims.op_Addition
                                                         (Prims.op_Subtraction
                                                          x_542ae837e29cce06af7feab4f366c1fd_8
                                                          x_ae567c2fb75be05905677af440075565_7)
                                                         x_ae567c2fb75be05905677af440075565_7))))
                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                     (Valid
                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(106,6-106,12)
                                                      (ApplyTT @x1 @x12)))
                                                    :qid @query.25))))
                                                :qid @query.24)))
                                             :qid @query.23)))
                                          :qid @query.22))))
                                      :qid @query.21)))
                                   :qid @query.20))))
                               :qid @query.19))))
                           :qid @query.17))))
                       :qid @query.15))))
                   :qid @query.14))))
               :qid @query.12))))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (not
             ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,5-104,21); use=FStar.Algebra.CommMonoid.Fold.fst(104,5-104,21)
             (=
              (Prims.op_AmpAmp
               (Prims.op_GreaterThan
                x_64adf08d2b2db30b4ad332da089b0fde_5
                x_ae567c2fb75be05905677af440075565_4)
               (Prims.op_GreaterThan
                x_542ae837e29cce06af7feab4f366c1fd_8
                x_ae567c2fb75be05905677af440075565_7))
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,6-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,6-111,3)
                (=
                 (Prims.op_AmpAmp
                  (Prims.op_GreaterThan
                   x_64adf08d2b2db30b4ad332da089b0fde_5
                   x_ae567c2fb75be05905677af440075565_4)
                  (Prims.op_GreaterThan
                   x_542ae837e29cce06af7feab4f366c1fd_8
                   x_ae567c2fb75be05905677af440075565_7))
                 @x2))
               ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                   (forall ((@x4 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                       (ApplyTT @x1 @x4))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                       (ApplyTT @x3 @x4)))
                     :weight 0
                     :pattern ((ApplyTT @x3 @x4))
                     :qid @query.28)))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                  (and
                   (implies
                    ;; def=FStar.Algebra.CommMonoid.Fold.fst(107,12-107,19); use=FStar.Algebra.CommMonoid.Fold.fst(107,12-107,19)
                    (=
                     (Prims.op_Equality
                      Prims.int
                      x_64adf08d2b2db30b4ad332da089b0fde_5
                      x_ae567c2fb75be05905677af440075565_4)
                     (BoxBool true))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                    (and
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(108,26-108,28)
                     (or
                      label_17
                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(108,26-108,28)
                      (BoxBool_proj_0
                       (FStar.IntegerIntervals.interval_condition
                        x_ae567c2fb75be05905677af440075565_4
                        (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                        x_ae567c2fb75be05905677af440075565_4)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                     (forall ((@x4 Term))
                      (! (implies
                        (and
                         (HasType @x4 Prims.int)
                         ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                         (= x_ae567c2fb75be05905677af440075565_4 @x4))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 x_1bc8b63856867dc736437f6620d44e24_1)
                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,17-23,18); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                            (=
                             (ApplyTT
                              x_f4f3a3683ba8f55419f0135f54e97b84_6
                              x_ae567c2fb75be05905677af440075565_4)
                             @x5))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(108,7-108,18)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.unit)
                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(108,7-108,18)
                               (Valid
                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Fold.fst(108,7-108,18)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                     uu___1217)
                                    x_1bc8b63856867dc736437f6620d44e24_1)
                                   x_388f8b63da8be1f15f7c2ea7a957fdd2_2)
                                  (ApplyTT
                                   x_f4f3a3683ba8f55419f0135f54e97b84_6
                                   x_ae567c2fb75be05905677af440075565_4))
                                 (ApplyTT
                                  x_f4f3a3683ba8f55419f0135f54e97b84_6
                                  x_ae567c2fb75be05905677af440075565_4))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                              (and
                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(109,18-109,24)
                               (or
                                label_18
                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(109,18-109,24)
                                (BoxBool_proj_0
                                 (FStar.IntegerIntervals.interval_condition
                                  x_ae567c2fb75be05905677af440075565_4
                                  (Prims.op_Addition x_64adf08d2b2db30b4ad332da089b0fde_5 (BoxInt 1))
                                  (Prims.op_Addition (BoxInt 0) x_ae567c2fb75be05905677af440075565_4))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (FStar.IntegerIntervals.ifrom_ito
                                     x_ae567c2fb75be05905677af440075565_4
                                     x_64adf08d2b2db30b4ad332da089b0fde_5))
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                   (=
                                    @x7
                                    (Prims.op_Addition
                                     (BoxInt 0)
                                     x_ae567c2fb75be05905677af440075565_4)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 x_1bc8b63856867dc736437f6620d44e24_1)
                                      ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                      (=
                                       (ApplyTT
                                        x_f4f3a3683ba8f55419f0135f54e97b84_6
                                        (Prims.op_Addition
                                         (BoxInt 0)
                                         x_ae567c2fb75be05905677af440075565_4))
                                       @x8))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                     (and
                                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(109,34-109,40)
                                      (or
                                       label_19
                                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(109,34-109,40)
                                       (BoxBool_proj_0
                                        (FStar.IntegerIntervals.interval_condition
                                         x_ae567c2fb75be05905677af440075565_7
                                         (Prims.op_Addition
                                          x_542ae837e29cce06af7feab4f366c1fd_8
                                          (BoxInt 1))
                                         (Prims.op_Addition
                                          (BoxInt 0)
                                          x_ae567c2fb75be05905677af440075565_7))))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x9
                                           (FStar.IntegerIntervals.ifrom_ito
                                            x_ae567c2fb75be05905677af440075565_7
                                            x_542ae837e29cce06af7feab4f366c1fd_8))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                          (=
                                           @x9
                                           (Prims.op_Addition
                                            (BoxInt 0)
                                            x_ae567c2fb75be05905677af440075565_7)))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 x_1bc8b63856867dc736437f6620d44e24_1)
                                             ;; def=Prims.fst(160,48-160,49); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                             (=
                                              (ApplyTT
                                               x_fab0925791925c67fb5861b06251dc99_9
                                               (Prims.op_Addition
                                                (BoxInt 0)
                                                x_ae567c2fb75be05905677af440075565_7))
                                              @x10))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 Prims.prop)
                                                ;; def=Prims.fst(620,13-620,14); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                (=
                                                 (Prims.eq2
                                                  uu___1217
                                                  x_1bc8b63856867dc736437f6620d44e24_1
                                                  (ApplyTT
                                                   x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                   (Prims.op_Addition
                                                    (BoxInt 0)
                                                    x_ae567c2fb75be05905677af440075565_4))
                                                  (ApplyTT
                                                   x_fab0925791925c67fb5861b06251dc99_9
                                                   (Prims.op_Addition
                                                    (BoxInt 0)
                                                    x_ae567c2fb75be05905677af440075565_7)))
                                                 @x11))
                                               ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(109,4-109,10)
                                               (and
                                                ;; def=FStar.Algebra.CommMonoid.Fold.fst(109,11-109,41); use=FStar.Algebra.CommMonoid.Fold.fst(109,4-109,10)
                                                (or
                                                 label_20
                                                 ;; def=FStar.Algebra.CommMonoid.Fold.fst(109,11-109,41); use=FStar.Algebra.CommMonoid.Fold.fst(109,4-109,10)
                                                 (=
                                                  (ApplyTT
                                                   x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                   (Prims.op_Addition
                                                    (BoxInt 0)
                                                    x_ae567c2fb75be05905677af440075565_4))
                                                  (ApplyTT
                                                   x_fab0925791925c67fb5861b06251dc99_9
                                                   (Prims.op_Addition
                                                    (BoxInt 0)
                                                    x_ae567c2fb75be05905677af440075565_7))))
                                                ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(109,4-109,10)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x12 Prims.unit)
                                                    ;; def=FStar.Algebra.CommMonoid.Fold.fst(109,11-109,41); use=FStar.Algebra.CommMonoid.Fold.fst(109,4-109,10)
                                                    (=
                                                     (ApplyTT
                                                      x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                      (Prims.op_Addition
                                                       (BoxInt 0)
                                                       x_ae567c2fb75be05905677af440075565_4))
                                                     (ApplyTT
                                                      x_fab0925791925c67fb5861b06251dc99_9
                                                      (Prims.op_Addition
                                                       (BoxInt 0)
                                                       x_ae567c2fb75be05905677af440075565_7))))
                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                   (and
                                                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(110,18-110,20)
                                                    (or
                                                     label_21
                                                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(110,18-110,20)
                                                     (BoxBool_proj_0
                                                      (FStar.IntegerIntervals.interval_condition
                                                       x_ae567c2fb75be05905677af440075565_4
                                                       (Prims.op_Addition
                                                        x_64adf08d2b2db30b4ad332da089b0fde_5
                                                        (BoxInt 1))
                                                       x_ae567c2fb75be05905677af440075565_4)))
                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                    (forall ((@x13 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x13 Prims.int)
                                                        ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                        (= x_ae567c2fb75be05905677af440075565_4 @x13))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                       (forall ((@x14 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x14
                                                            x_1bc8b63856867dc736437f6620d44e24_1)
                                                           ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                           (=
                                                            (ApplyTT
                                                             x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                             x_ae567c2fb75be05905677af440075565_4)
                                                            @x14))
                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                          (and
                                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(110,30-110,32)
                                                           (or
                                                            label_22
                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(110,30-110,32)
                                                            (BoxBool_proj_0
                                                             (FStar.IntegerIntervals.interval_condition
                                                              x_ae567c2fb75be05905677af440075565_7
                                                              (Prims.op_Addition
                                                               x_542ae837e29cce06af7feab4f366c1fd_8
                                                               (BoxInt 1))
                                                              x_ae567c2fb75be05905677af440075565_7)))
                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                           (forall ((@x15 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x15 Prims.int)
                                                               ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                               (=
                                                                x_ae567c2fb75be05905677af440075565_7
                                                                @x15))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                              (forall ((@x16 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x16
                                                                   x_1bc8b63856867dc736437f6620d44e24_1)
                                                                  ;; def=Prims.fst(160,48-160,49); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                                  (=
                                                                   (ApplyTT
                                                                    x_fab0925791925c67fb5861b06251dc99_9
                                                                    x_ae567c2fb75be05905677af440075565_7)
                                                                   @x16))
                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                                 (forall ((@x17 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x17 Prims.prop)
                                                                     ;; def=Prims.fst(620,13-620,14); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                                                                     (=
                                                                      (Prims.eq2
                                                                       uu___1217
                                                                       x_1bc8b63856867dc736437f6620d44e24_1
                                                                       (ApplyTT
                                                                        x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                                        x_ae567c2fb75be05905677af440075565_4)
                                                                       (ApplyTT
                                                                        x_fab0925791925c67fb5861b06251dc99_9
                                                                        x_ae567c2fb75be05905677af440075565_7))
                                                                      @x17))
                                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                    (and
                                                                     ;; def=FStar.Algebra.CommMonoid.Fold.fst(110,11-110,33); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                     (or
                                                                      label_23
                                                                      ;; def=FStar.Algebra.CommMonoid.Fold.fst(110,11-110,33); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                      (=
                                                                       (ApplyTT
                                                                        x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                                        x_ae567c2fb75be05905677af440075565_4)
                                                                       (ApplyTT
                                                                        x_fab0925791925c67fb5861b06251dc99_9
                                                                        x_ae567c2fb75be05905677af440075565_7)))
                                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                     (forall ((@x18 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x18 Prims.unit)
                                                                         ;; def=FStar.Algebra.CommMonoid.Fold.fst(110,11-110,33); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                         (=
                                                                          (ApplyTT
                                                                           x_f4f3a3683ba8f55419f0135f54e97b84_6
                                                                           x_ae567c2fb75be05905677af440075565_4)
                                                                          (ApplyTT
                                                                           x_fab0925791925c67fb5861b06251dc99_9
                                                                           x_ae567c2fb75be05905677af440075565_7)))
                                                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                        (Valid
                                                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(110,4-110,10)
                                                                         (ApplyTT @x3 @x18)))
                                                                       :qid @query.43))))
                                                                   :qid @query.42)))
                                                                :qid @query.41)))
                                                             :qid @query.40))))
                                                         :qid @query.39)))
                                                      :qid @query.38))))
                                                  :qid @query.37))))
                                              :qid @query.36)))
                                           :qid @query.35)))
                                        :qid @query.34))))
                                    :qid @query.33)))
                                 :qid @query.32))))
                             :qid @query.31)))
                          :qid @query.30)))
                       :qid @query.29))))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                    (not
                     ;; def=FStar.Algebra.CommMonoid.Fold.fst(107,12-107,19); use=FStar.Algebra.CommMonoid.Fold.fst(107,12-107,19)
                     (=
                      (Prims.op_Equality
                       Prims.int
                       x_64adf08d2b2db30b4ad332da089b0fde_5
                       x_ae567c2fb75be05905677af440075565_4)
                      (BoxBool true)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.bool)
                        ;; def=FStar.Algebra.CommMonoid.Fold.fst(107,9-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(107,9-111,3)
                        (=
                         (Prims.op_Equality
                          Prims.int
                          x_64adf08d2b2db30b4ad332da089b0fde_5
                          x_ae567c2fb75be05905677af440075565_4)
                         @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                       (forall ((@x5 Term))
                        (! (implies
                          (HasType @x5 Prims.unit)
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
                           (ApplyTT @x3 @x5)))
                         :qid @query.45)))
                      :qid @query.44)))))
                 :qid @query.27)))
              :qid @query.26)))))
         :qid @query.10)))
      :qid @query.7))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_23")
(echo "label_22")
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1217 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun
 Tm_refine_f45d88258ed3157053275b43936230fd
 (Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_f45d88258ed3157053275b43936230fd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_f45d88258ed3157053275b43936230fd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f45d88258ed3157053275b43936230fd))
  :named refinement_kinding_Tm_refine_f45d88258ed3157053275b43936230fd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_f45d88258ed3157053275b43936230fd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x7 @x8 @x9 @u2))
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
      (Valid
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction @x3 @x4)
        (Prims.op_Subtraction @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_f45d88258ed3157053275b43936230fd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_f45d88258ed3157053275b43936230fd))
  :named refinement_interpretation_Tm_refine_f45d88258ed3157053275b43936230fd))
; haseq for Tm_refine_f45d88258ed3157053275b43936230fd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(104,2-111,3)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_f45d88258ed3157053275b43936230fd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x5 @x6 @x7 @u0))))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_f45d88258ed3157053275b43936230fd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_f45d88258ed3157053275b43936230fd))
  :named haseqTm_refine_f45d88258ed3157053275b43936230fd))
; i: under (closed_interval_size m0 mk) -> Prims.GTot prop
(declare-fun Tm_arrow_00e0f23ca85da9d2e37687934737f407 (Term Term) Term)
; kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,32-102,66); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
(declare-fun Tm_abs_eb009fc309a7a3a49e140cb7c417032f (Term Term Universe Term Term Term Term) Term)
; typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1))
    :pattern ((Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
  :named typing_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
; interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Prims.eq2
      @u3
      @x4
      (ApplyTT @x5 (Prims.op_Addition @x0 @x1))
      (ApplyTT @x6 (Prims.op_Addition @x0 @x7))))
    :pattern ((ApplyTT (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
  :named interpretation_Tm_abs_eb009fc309a7a3a49e140cb7c417032f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
       (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6)))
     ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
     (forall ((@x7 Term))
      (! (implies
        (HasType
         @x7
         (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1)))
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
        (= (ApplyTT @x4 (Prims.op_Addition @x7 @x0)) (ApplyTT @x5 (Prims.op_Addition @x7 @x6))))
       :qid l_quant_interp_191812a8d01d0d49a71def2858f4aaef.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
        (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x0 @x1 @u2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_191812a8d01d0d49a71def2858f4aaef))
  :named l_quant_interp_191812a8d01d0d49a71def2858f4aaef))
; Encoding query formula : forall (c: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq) (m0: Prims.int)
;   (mk: FStar.IntegerIntervals.not_less_than m0)
;   (expr1: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c)) (n0: Prims.int)
;   (nk: FStar.IntegerIntervals.not_less_than n0)
;   (expr2: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c)) (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c) (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (m0: Prims.int) (mk: FStar.IntegerIntervals.not_less_than m0)
;   (expr1: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c)) (n0: Prims.int)
;   (nk: FStar.IntegerIntervals.not_less_than n0)
;   (expr2: (_: FStar.IntegerIntervals.ifrom_ito n0 nk -> c){mk - m0 << mk - m0}).
;   (mk - m0 = nk - n0 ==>
;     (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;         FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;         (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;             return_val == i + m0 ==>
;             (forall (any_result: c).
;                 expr1 (i + m0) == any_result ==>
;                 FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0))))) /\
;   (forall (any_result: Prims.prop).
;       (mk - m0 = nk - n0) /\
;       (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;           expr1 (i + m0) == expr2 (i + n0)) ==
;       any_result ==>
;       mk - m0 = nk - n0 ==>
;       (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;           FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0) /\
;           (forall (return_val: FStar.IntegerIntervals.ifrom_ito m0 mk).
;               return_val == i + m0 ==>
;               (forall (any_result: c).
;                   expr1 (i + m0) == any_result ==>
;                   FStar.IntegerIntervals.interval_condition n0 (nk + 1) (i + n0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_offset_irrelevance_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,0-111,3); use=FStar.Algebra.CommMonoid.Fold.fst(96,0-111,3)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term)
      (@x17 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1217))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1217 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___1217 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___1217))
       (HasType @x6 Prims.int)
       (HasType @x7 (FStar.IntegerIntervals.not_less_than @x6))
       (HasType @x8 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x6 @x7 @x0 uu___1217))
       (HasType @x9 (Tm_type uu___1217))
       (HasType @x10 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1217 @x9))
       (HasType @x11 (FStar.Algebra.CommMonoid.Equiv.cm uu___1217 @x9 @x10))
       (HasType @x12 Prims.int)
       (HasType @x13 (FStar.IntegerIntervals.not_less_than @x12))
       (HasType @x14 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x12 @x13 @x9 uu___1217))
       (HasType @x15 Prims.int)
       (HasType @x16 (FStar.IntegerIntervals.not_less_than @x15))
       (HasType
        @x17
        (Tm_refine_f45d88258ed3157053275b43936230fd uu___1217 @x13 @x12 @x4 @x3 @x15 @x16 @x9)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
      (and
       (implies
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
        (= (Prims.op_Subtraction @x13 @x12) (Prims.op_Subtraction @x16 @x15))
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
        (forall ((@x18 Term))
         (! (implies
           (HasType
            @x18
            (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x12 @x13)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
           (and
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
            (or
             label_1
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
             (BoxBool_proj_0
              (FStar.IntegerIntervals.interval_condition
               @x12
               (Prims.op_Addition @x13 (BoxInt 1))
               (Prims.op_Addition @x18 @x12))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
            (forall ((@x19 Term))
             (! (implies
               (and
                (HasType @x19 (FStar.IntegerIntervals.ifrom_ito @x12 @x13))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                (= @x19 (Prims.op_Addition @x18 @x12)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
               (forall ((@x20 Term))
                (! (implies
                  (and
                   (HasType @x20 @x9)
                   ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                   (= (ApplyTT @x14 (Prims.op_Addition @x18 @x12)) @x20))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                  (or
                   label_2
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     @x15
                     (Prims.op_Addition @x16 (BoxInt 1))
                     (Prims.op_Addition @x18 @x15)))))
                 :qid @query.3)))
              :qid @query.2))))
          :qid @query.1)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
       (forall ((@x18 Term))
        (! (implies
          (and
           (HasType @x18 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-111,3)
           (=
            (Prims.l_and
             (Prims.b2t
              (Prims.op_Equality
               Prims.int
               (Prims.op_Subtraction @x13 @x12)
               (Prims.op_Subtraction @x16 @x15)))
             (Prims.l_Forall
              U_zero
              (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x12 @x13))
              (Tm_abs_eb009fc309a7a3a49e140cb7c417032f @x12 @x13 uu___1217 @x9 @x14 @x17 @x15)))
            @x18)
           ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
           (= (Prims.op_Subtraction @x13 @x12) (Prims.op_Subtraction @x16 @x15)))
          ;; def=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
          (forall ((@x19 Term))
           (! (implies
             (HasType
              @x19
              (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x12 @x13)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
             (and
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
              (or
               label_3
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
               (BoxBool_proj_0
                (FStar.IntegerIntervals.interval_condition
                 @x12
                 (Prims.op_Addition @x13 (BoxInt 1))
                 (Prims.op_Addition @x19 @x12))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
              (forall ((@x20 Term))
               (! (implies
                 (and
                  (HasType @x20 (FStar.IntegerIntervals.ifrom_ito @x12 @x13))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                  (= @x20 (Prims.op_Addition @x19 @x12)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                 (forall ((@x21 Term))
                  (! (implies
                    (and
                     (HasType @x21 @x9)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                     (= (ApplyTT @x14 (Prims.op_Addition @x19 @x12)) @x21))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                    (or
                     label_4
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(96,8-96,37)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       @x15
                       (Prims.op_Addition @x16 (BoxInt 1))
                       (Prims.op_Addition @x19 @x15)))))
                   :qid @query.7)))
                :qid @query.6))))
            :qid @query.5)))
         :qid @query.4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_offset_irrelevance_lemma, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___175 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: under (closed_interval_size m0 mk) -> c
(declare-fun Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 (Term Term Term Universe) Term)
; kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,36-110,77); use=FStar.Algebra.CommMonoid.Fold.fsti(110,43-110,82)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,36-110,77); use=FStar.Algebra.CommMonoid.Fold.fsti(110,43-110,82)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,36-110,77); use=FStar.Algebra.CommMonoid.Fold.fsti(110,43-110,82)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,36-110,77); use=FStar.Algebra.CommMonoid.Fold.fsti(110,43-110,82)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; _: under (closed_interval_size m0 mk) -> Prims.GTot prop
(declare-fun Tm_arrow_00e0f23ca85da9d2e37687934737f407 (Term Term) Term)
; kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,32-111,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,32-111,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,32-111,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,32-111,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
(declare-fun Tm_refine_a72ad90586b20da42c6dda1fc67e394e (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named refinement_kinding_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
         ;; def=FStar.Algebra.CommMonoid.Fold.fsti(112,25-112,48); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
         (= (ApplyTT @x5 @x7) (ApplyTT @x6 (Prims.op_Addition @x7 @x3))))
        :qid refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
; haseq for Tm_refine_a72ad90586b20da42c6dda1fc67e394e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named haseqTm_refine_a72ad90586b20da42c6dda1fc67e394e))

(declare-fun Tm_abs_e6d5511d93245d580d58153c0a91312d (Term Term Universe Term Term Term) Term)
; typing_Tm_abs_e6d5511d93245d580d58153c0a91312d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1))
    :pattern ((Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_e6d5511d93245d580d58153c0a91312d))
  :named typing_Tm_abs_e6d5511d93245d580d58153c0a91312d))
; interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_e6d5511d93245d580d58153c0a91312d @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x0) (ApplyTT @x6 (Prims.op_Addition @x0 @x1))))
    :pattern ((ApplyTT (Tm_abs_e6d5511d93245d580d58153c0a91312d @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d))
  :named interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
       (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5)))
     ;; def=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50); use=FStar.Algebra.CommMonoid.Fold.fsti(111,20-112,50)
     (forall ((@x6 Term))
      (! (implies
        (HasType
         @x6
         (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1)))
        ;; def=FStar.Algebra.CommMonoid.Fold.fsti(112,25-112,48); use=FStar.Algebra.CommMonoid.Fold.fsti(112,25-112,48)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 (Prims.op_Addition @x6 @x0))))
       :qid l_quant_interp_dd0ac6aefa631459044b0fc1db025255.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
        (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_dd0ac6aefa631459044b0fc1db025255))
  :named l_quant_interp_dd0ac6aefa631459044b0fc1db025255))


; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (m0: Prims.int)
;   (mk: FStar.IntegerIntervals.not_less_than m0)
;   (expr1: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c))
;   (expr2:
;   (_: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk) -> c)).
;   (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;       (* - Subtyping check failed\n  - Expected type FStar.IntegerIntervals.ifrom_ito m0 mk got type Prims.int *)
;       FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0)) /\
;   (forall (any_result:
;       (_: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)
;           -> Prims.GTot Prims.prop)).
;       (fun i -> expr2 i == expr1 (i + m0)) == any_result ==>
;       (forall (any_result: Prims.prop).
;           (forall (i:
;               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;               expr2 i == expr1 (i + m0)) ==
;           any_result ==>
;           (forall (i:
;               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;               (* - Subtyping check failed\n  - Expected type FStar.IntegerIntervals.ifrom_ito m0 mk got type Prims.int *)
;               FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0)) /\
;           (forall (_:
;               Prims.squash (forall (i:
;                     FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk))
;                   .
;                     expr2 i == expr1 (i + m0))).
;               (* - Could not prove post-condition *)
;               mk - m0 > -1 /\
;               (forall (return_val: FStar.IntegerIntervals.not_less_than 0).
;                   return_val == mk - m0 ==>
;                   (forall (t: Prims.int).
;                       FStar.IntegerIntervals.interval_condition 0 (mk - m0 + 1) t ==>
;                       FStar.IntegerIntervals.interval_condition 0
;                         (FStar.IntegerIntervals.closed_interval_size m0 mk)
;                         t)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Algebra.CommMonoid.Fold.fold_offset_elimination_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,0-113,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,0-113,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___175))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___175 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___175 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___175))
       (HasType @x6 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x3 @x4 @x0 uu___175)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
      (and
       ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
       (forall ((@x7 Term))
        (! (implies
          (HasType
           @x7
           (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(112,42-112,48)
          (or
           label_1
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(112,42-112,48)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             @x3
             (Prims.op_Addition @x4 (BoxInt 1))
             (Prims.op_Addition @x7 @x3)))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x3 @x4))
           ;; def=Prims.fst(264,55-264,56); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
           (= (Tm_abs_e6d5511d93245d580d58153c0a91312d @x3 @x4 uu___175 @x0 @x6 @x5) @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
              (=
               (Prims.l_Forall
                U_zero
                (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4))
                (Tm_abs_e6d5511d93245d580d58153c0a91312d @x3 @x4 uu___175 @x0 @x6 @x5))
               @x8))
             ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
             (and
              ;; def=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65); use=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65)
              (forall ((@x9 Term))
               (! (implies
                 (HasType
                  @x9
                  (FStar.IntegerIntervals.under
                   (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(111,4-111,9)
                 (or
                  label_2
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65)
                  (BoxBool_proj_0
                   (FStar.IntegerIntervals.interval_condition
                    @x3
                    (Prims.op_Addition @x4 (BoxInt 1))
                    (Prims.op_Addition @x9 @x3)))))
                :qid @query.4))
              ;; def=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66); use=FStar.Algebra.CommMonoid.Fold.fsti(107,38-113,66)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e uu___175 @x3 @x4 @x6 @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65)
                 (and
                  ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(113,52-113,59)
                  (or
                   label_3
                   ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fsti(113,52-113,59)
                   (> (BoxInt_proj_0 (Prims.op_Subtraction @x4 @x3)) (BoxInt_proj_0 (BoxInt -1))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (FStar.IntegerIntervals.not_less_than (BoxInt 0)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fsti(113,19-113,65)
                      (= @x10 (Prims.op_Subtraction @x4 @x3)))
                     ;; def=FStar.Algebra.CommMonoid.Fold.fsti(113,60-113,65); use=FStar.Algebra.CommMonoid.Fold.fsti(113,60-113,65)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Prims.int)
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(113,60-113,65)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           (BoxInt 0)
                           (Prims.op_Addition (Prims.op_Subtraction @x4 @x3) (BoxInt 1))
                           @x11)))
                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(113,60-113,65)
                        (or
                         label_4
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fsti(113,60-113,65)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           (BoxInt 0)
                           (FStar.IntegerIntervals.closed_interval_size @x3 @x4)
                           @x11))))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.3)))
         :qid @query.2))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_offset_elimination_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___175 () Universe)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: under (closed_interval_size m0 mk) -> c
(declare-fun Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 (Term Term Term Universe) Term)
; kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(113,35-116,72); use=FStar.Algebra.CommMonoid.Fold.fst(116,38-116,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named kinding_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(113,35-116,72); use=FStar.Algebra.CommMonoid.Fold.fst(116,38-116,77)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x2 @x3 @x4 @u5)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(113,35-116,72); use=FStar.Algebra.CommMonoid.Fold.fst(116,38-116,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(113,35-116,72); use=FStar.Algebra.CommMonoid.Fold.fst(116,38-116,77)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x1 @x2 @x3 @u4)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0))
; _: under (closed_interval_size m0 mk) -> Prims.GTot prop
(declare-fun Tm_arrow_00e0f23ca85da9d2e37687934737f407 (Term Term) Term)
; kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,32-117,66); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named kinding_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,32-117,66); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x2 @x3)))
    :qid FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_pre_typing_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
; interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,32-117,66); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,32-117,66); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x1 @x2)))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x1 @x2)))
    :qid FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
  :named FStar.Algebra.CommMonoid.Fold_interpretation_Tm_arrow_00e0f23ca85da9d2e37687934737f407))
(declare-fun Tm_refine_a72ad90586b20da42c6dda1fc67e394e (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named refinement_kinding_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
         ;; def=FStar.Algebra.CommMonoid.Fold.fst(118,25-118,48); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
         (= (ApplyTT @x5 @x7) (ApplyTT @x6 (Prims.op_Addition @x7 @x3))))
        :qid refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named refinement_interpretation_Tm_refine_a72ad90586b20da42c6dda1fc67e394e))
; haseq for Tm_refine_a72ad90586b20da42c6dda1fc67e394e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a72ad90586b20da42c6dda1fc67e394e @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a72ad90586b20da42c6dda1fc67e394e))
  :named haseqTm_refine_a72ad90586b20da42c6dda1fc67e394e))

(declare-fun Tm_abs_e6d5511d93245d580d58153c0a91312d (Term Term Universe Term Term Term) Term)
; typing_Tm_abs_e6d5511d93245d580d58153c0a91312d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x0 @x1))
    :pattern ((Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_e6d5511d93245d580d58153c0a91312d))
  :named typing_Tm_abs_e6d5511d93245d580d58153c0a91312d))
; interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_e6d5511d93245d580d58153c0a91312d @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x0) (ApplyTT @x6 (Prims.op_Addition @x0 @x1))))
    :pattern ((ApplyTT (Tm_abs_e6d5511d93245d580d58153c0a91312d @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d))
  :named interpretation_Tm_abs_e6d5511d93245d580d58153c0a91312d))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
       (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5)))
     ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
     (forall ((@x6 Term))
      (! (implies
        (HasType
         @x6
         (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1)))
        ;; def=FStar.Algebra.CommMonoid.Fold.fst(118,25-118,48); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 (Prims.op_Addition @x6 @x0))))
       :qid l_quant_interp_dd0ac6aefa631459044b0fc1db025255.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x0 @x1))
        (Tm_abs_e6d5511d93245d580d58153c0a91312d @x0 @x1 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_dd0ac6aefa631459044b0fc1db025255))
  :named l_quant_interp_dd0ac6aefa631459044b0fc1db025255))



; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (m0: Prims.int)
;   (mk: FStar.IntegerIntervals.not_less_than m0)
;   (expr1: (_: FStar.IntegerIntervals.ifrom_ito m0 mk -> c))
;   (expr2:
;   (_: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk) -> c)).
;   (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;       (* - Subtyping check failed\n  - Expected type FStar.IntegerIntervals.ifrom_ito m0 mk got type Prims.int *)
;       FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0)) /\
;   (forall (any_result:
;       (_: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)
;           -> Prims.GTot Prims.prop)).
;       (fun i -> expr2 i == expr1 (i + m0)) == any_result ==>
;       (forall (any_result: Prims.prop).
;           (forall (i:
;               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;               expr2 i == expr1 (i + m0)) ==
;           any_result ==>
;           (forall (i:
;               FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;               (* - Subtyping check failed\n  - Expected type FStar.IntegerIntervals.ifrom_ito m0 mk got type Prims.int *)
;               FStar.IntegerIntervals.interval_condition m0 (mk + 1) (i + m0)) /\
;           (forall (_:
;               Prims.squash (forall (i:
;                     FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk))
;                   .
;                     expr2 i == expr1 (i + m0))).
;               (* - Could not prove post-condition *)
;               mk - m0 > -1 /\
;               (forall (return_val: FStar.IntegerIntervals.not_less_than 0).
;                   return_val == mk - m0 ==>
;                   (forall (t: Prims.int).
;                       FStar.IntegerIntervals.interval_condition 0 (mk - m0 + 1) t ==>
;                       FStar.IntegerIntervals.interval_condition 0
;                         (FStar.IntegerIntervals.closed_interval_size m0 mk)
;                         t))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (i: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;           expr2 i == expr1 (i + m0)) /\
;       (forall (pure_result: Prims.unit).
;           FStar.Algebra.CommMonoid.Fold.fold cm m0 mk expr1 ==
;           FStar.Algebra.CommMonoid.Fold.fold cm 0 (mk - m0) expr2 ==>
;           p pure_result) ==>
;       mk - m0 > -1 /\
;       (forall (return_val: FStar.IntegerIntervals.not_less_than 0).
;           return_val == mk - m0 ==>
;           (forall (t: Prims.int).
;               FStar.IntegerIntervals.interval_condition 0 (mk - m0 + 1) t ==>
;               FStar.IntegerIntervals.interval_condition 0
;                 (FStar.IntegerIntervals.closed_interval_size m0 mk)
;                 t) /\
;           (forall (any_result:
;               (_: FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)
;                   -> c)).
;               expr2 == any_result ==>
;               mk - m0 = mk - m0 - 0 /\
;               (forall (i:
;                   FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size m0 mk)).
;                   expr1 (i + m0) == expr2 (i + 0)) /\
;               (forall (pure_result: Prims.unit).
;                   FStar.Algebra.CommMonoid.Fold.fold cm m0 mk expr1 ==
;                   FStar.Algebra.CommMonoid.Fold.fold cm 0 (mk - m0) expr2 ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fold_offset_elimination_lemma’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___175))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___175 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___175 @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 (FStar.IntegerIntervals.not_less_than @x3))
       (HasType @x5 (Tm_arrow_aa428c82047382bf4b22028bc83c60fe @x3 @x4 @x0 uu___175))
       (HasType @x6 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x3 @x4 @x0 uu___175)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
       (forall ((@x7 Term))
        (! (implies
          (HasType
           @x7
           (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(118,42-118,48)
          (or
           label_1
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             @x3
             (Prims.op_Addition @x4 (BoxInt 1))
             (Prims.op_Addition @x7 @x3)))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Tm_arrow_00e0f23ca85da9d2e37687934737f407 @x3 @x4))
           ;; def=Prims.fst(264,55-264,56); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
           (= (Tm_abs_e6d5511d93245d580d58153c0a91312d @x3 @x4 uu___175 @x0 @x6 @x5) @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (=
               (Prims.l_Forall
                U_zero
                (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4))
                (Tm_abs_e6d5511d93245d580d58153c0a91312d @x3 @x4 uu___175 @x0 @x6 @x5))
               @x8))
             ;; def=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
             (and
              ;; def=FStar.Algebra.CommMonoid.Fold.fst(119,19-119,65); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (forall ((@x9 Term))
               (! (implies
                 (HasType
                  @x9
                  (FStar.IntegerIntervals.under
                   (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(117,4-117,9)
                 (or
                  label_2
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                  (BoxBool_proj_0
                   (FStar.IntegerIntervals.interval_condition
                    @x3
                    (Prims.op_Addition @x4 (BoxInt 1))
                    (Prims.op_Addition @x9 @x3)))))
                :qid @query.4))
              ;; def=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (Tm_refine_a72ad90586b20da42c6dda1fc67e394e uu___175 @x3 @x4 @x6 @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                 (and
                  ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(119,52-119,59)
                  (or
                   label_3
                   ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                   (> (BoxInt_proj_0 (Prims.op_Subtraction @x4 @x3)) (BoxInt_proj_0 (BoxInt -1))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (FStar.IntegerIntervals.not_less_than (BoxInt 0)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                      (= @x10 (Prims.op_Subtraction @x4 @x3)))
                     ;; def=FStar.Algebra.CommMonoid.Fold.fst(119,60-119,65); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Prims.int)
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           (BoxInt 0)
                           (Prims.op_Addition (Prims.op_Subtraction @x4 @x3) (BoxInt 1))
                           @x11)))
                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(119,60-119,65)
                        (or
                         label_4
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           (BoxInt 0)
                           (FStar.IntegerIntervals.closed_interval_size @x3 @x4)
                           @x11))))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.3)))
         :qid @query.2))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Algebra.CommMonoid.Fold.fst(117,20-118,50); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
           (forall ((@x8 Term))
            (! (implies
              (HasType
               @x8
               (FStar.IntegerIntervals.under (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
              ;; def=FStar.Algebra.CommMonoid.Fold.fst(118,25-118,48); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (= (ApplyTT @x6 @x8) (ApplyTT @x5 (Prims.op_Addition @x8 @x3))))
             :qid @query.9))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_5 (HasType @x8 Prims.unit))
               ;; def=FStar.Algebra.CommMonoid.Fold.fst(119,19-119,65); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
               (or
                label_6
                ;; def=FStar.Algebra.CommMonoid.Fold.fst(119,19-119,65); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                (=
                 (FStar.Algebra.CommMonoid.Fold.fold uu___175 @x0 @x1 @x2 @x3 @x4 @x5)
                 (FStar.Algebra.CommMonoid.Fold.fold
                  uu___175
                  @x0
                  @x1
                  @x2
                  (BoxInt 0)
                  (Prims.op_Subtraction @x4 @x3)
                  @x6))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                (ApplyTT @x7 @x8)))
             :qid @query.10)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
          (and
           ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(121,51-121,58)
           (or
            label_7
            ;; def=FStar.IntegerIntervals.fst(24,35-24,38); use=FStar.Algebra.CommMonoid.Fold.fst(121,51-121,58)
            (> (BoxInt_proj_0 (Prims.op_Subtraction @x4 @x3)) (BoxInt_proj_0 (BoxInt -1))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (FStar.IntegerIntervals.not_less_than (BoxInt 0)))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
               (= @x8 (Prims.op_Subtraction @x4 @x3)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
              (and
               ;; def=FStar.Algebra.CommMonoid.Fold.fst(121,59-121,64); use=FStar.Algebra.CommMonoid.Fold.fst(121,59-121,64)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 Prims.int)
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,59-121,64)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (Prims.op_Addition (Prims.op_Subtraction @x4 @x3) (BoxInt 1))
                     @x9)))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,59-121,64)
                  (or
                   label_8
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Algebra.CommMonoid.Fold.fst(121,59-121,64)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.IntegerIntervals.closed_interval_size @x3 @x4)
                     @x9))))
                 :qid @query.12))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (Tm_arrow_6abf44dc7034eb1cbcced59dbed2e2f0 @x3 @x4 @x0 uu___175))
                   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(100,35-100,40); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,64)
                   (= @x6 @x9))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                  (and
                   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                   (or
                    label_9
                    ;; def=FStar.Algebra.CommMonoid.Fold.fsti(101,21-101,40); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                    (=
                     (Prims.op_Subtraction @x4 @x3)
                     (Prims.op_Subtraction (Prims.op_Subtraction @x4 @x3) (BoxInt 0))))
                   ;; def=FStar.Algebra.CommMonoid.Fold.fsti(102,21-103,53); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType
                       @x10
                       (FStar.IntegerIntervals.under
                        (FStar.IntegerIntervals.closed_interval_size @x3 @x4)))
                      ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                      (or
                       label_10
                       ;; def=FStar.Algebra.CommMonoid.Fold.fsti(103,24-103,52); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                       (=
                        (ApplyTT @x5 (Prims.op_Addition @x10 @x3))
                        (ApplyTT @x6 (Prims.op_Addition @x10 (BoxInt 0))))))
                     :qid @query.14))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Prims.unit)
                       ;; def=FStar.Algebra.CommMonoid.Fold.fsti(104,19-104,61); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                       (=
                        (FStar.Algebra.CommMonoid.Fold.fold uu___175 @x0 @x1 @x2 @x3 @x4 @x5)
                        (FStar.Algebra.CommMonoid.Fold.fold
                         uu___175
                         @x0
                         @x1
                         @x2
                         (BoxInt 0)
                         (Prims.op_Subtraction @x4 @x3)
                         @x6)))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Fold.fst(121,4-121,33)
                       (ApplyTT @x7 @x10)))
                     :qid @query.15))))
                 :qid @query.13))))
             :qid @query.11))))
         :qid @query.8))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Fold.fold_offset_elimination_lemma, 2)
; STATUS: unsat
