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

(declare-fun FStar.IntegerIntervals.interval (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_condition (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_type (Term Term) Term)
(declare-fun FStar.IntegerIntervals.under (Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.init (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
; i: Prims.nat{i < len} -> a
(declare-fun Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 (Term Term Universe) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6959ac18c29651968b9d17a7c939bd69 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.IntegerIntervals.fst(84,4-84,48)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2)))
    :qid refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; haseq for Tm_refine_6959ac18c29651968b9d17a7c939bd69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0))))
    :qid haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))


; i: nat{i < n} -> under n
(declare-fun Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 (Term) Term)
; kinding_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
  :named kinding_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x2)))
    :qid FStar.IntegerIntervals_pre_typing_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
  :named FStar.IntegerIntervals_pre_typing_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
; interpretation_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.IntegerIntervals.fst(84,4-84,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x1))
     (and
      ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.IntegerIntervals.fst(84,4-84,48)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x2) (FStar.IntegerIntervals.under @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.IntegerIntervals_interpretation_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x1)))
    :qid FStar.IntegerIntervals_interpretation_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
  :named FStar.IntegerIntervals_interpretation_Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8))
; x: under n -> under n
(declare-fun Tm_arrow_257a53890f49995b0f689694ec797771 (Term) Term)
; kinding_Tm_arrow_257a53890f49995b0f689694ec797771
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_257a53890f49995b0f689694ec797771 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_257a53890f49995b0f689694ec797771 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_257a53890f49995b0f689694ec797771))
  :named kinding_Tm_arrow_257a53890f49995b0f689694ec797771))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_257a53890f49995b0f689694ec797771 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_257a53890f49995b0f689694ec797771 @x2)))
    :qid FStar.IntegerIntervals_pre_typing_Tm_arrow_257a53890f49995b0f689694ec797771))
  :named FStar.IntegerIntervals_pre_typing_Tm_arrow_257a53890f49995b0f689694ec797771))
; interpretation_Tm_arrow_257a53890f49995b0f689694ec797771
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_257a53890f49995b0f689694ec797771 @x1))
     (and
      ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x2) (FStar.IntegerIntervals.under @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_257a53890f49995b0f689694ec797771 @x1)))
    :qid FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771))
  :named FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771))
(declare-fun Tm_abs_07607a90cdec640007c6e8f2e5d63494 (Term) Term)
; typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,32-84,33); use=FStar.IntegerIntervals.fst(84,46-84,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0)
     (Tm_arrow_257a53890f49995b0f689694ec797771 @x0))
    :pattern ((Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0))
    :qid typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
  :named typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
; interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,32-84,33); use=FStar.IntegerIntervals.fst(84,46-84,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x1) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x1) @x0))
    :qid interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
  :named interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494))






; Encoding query formula : forall (n: Prims.nat).
;   (forall (f: FStar.Seq.Base.seq (FStar.IntegerIntervals.under n)).
;       Prims.hasEq Prims.nat /\
;       (FStar.Seq.Base.length f = n ==>
;         (forall (k: FStar.IntegerIntervals.under n).
;             (FStar.IntegerIntervals.under n ==
;               t:
;               Prims.int{FStar.IntegerIntervals.interval_condition 0 n t} ==>
;               Prims.hasEq (FStar.IntegerIntervals.under n)) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.IntegerIntervals.under n ==>
;                 FStar.IntegerIntervals.interval_condition 0 n k ==>
;                 k >= 0 /\ k < FStar.Seq.Base.length f)))) /\
;   (forall (_: i: Prims.nat{i < n}).
;       _ >= 0 /\ _ < n ==> FStar.IntegerIntervals.interval_condition 0 n _) /\
;   (forall (any_result: (i: Prims.nat{i < n} -> FStar.IntegerIntervals.under n)).
;       (fun x -> x) == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq (FStar.IntegerIntervals.under n)).
;           FStar.Seq.Base.init n (fun x -> x) == any_result ==>
;           FStar.Seq.Base.length (FStar.Seq.Base.init n (fun x -> x)) = n /\
;           (forall (k: FStar.IntegerIntervals.under n).
;               FStar.Seq.Base.index (FStar.Seq.Base.init n (fun x -> x)) k = k)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let indices_seq’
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
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(427,77-427,89); use=FStar.IntegerIntervals.fst(80,4-84,48)
      (and
       ;; def=FStar.IntegerIntervals.fst(84,4-84,48); use=FStar.IntegerIntervals.fst(84,4-84,48)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.Seq.Base.seq U_zero (FStar.IntegerIntervals.under @x0)))
          ;; def=FStar.IntegerIntervals.fst(81,7-82,58); use=FStar.IntegerIntervals.fst(84,4-84,48)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(81,22-81,28)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(84,4-84,48)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(84,4-84,48)
             (Prims.hasEq U_zero Prims.nat)))
           (implies
            ;; def=FStar.IntegerIntervals.fst(81,7-81,34); use=FStar.IntegerIntervals.fst(84,4-84,48)
            (= (FStar.Seq.Base.length U_zero (FStar.IntegerIntervals.under @x0) @x1) @x0)
            ;; def=FStar.IntegerIntervals.fst(81,7-82,58); use=FStar.IntegerIntervals.fst(84,4-84,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.IntegerIntervals.under @x0))
               ;; def=Prims.fst(427,77-427,89); use=FStar.IntegerIntervals.fst(84,4-84,48)
               (and
                (implies
                 ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.IntegerIntervals.fst(84,4-84,48)
                 (=
                  (FStar.IntegerIntervals.under @x0)
                  (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(82,29-82,49)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(84,4-84,48)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.IntegerIntervals.fst(84,4-84,48)
                   (Prims.hasEq U_zero (FStar.IntegerIntervals.under @x0)))))
                ;; def=Prims.fst(322,2-322,58); use=FStar.IntegerIntervals.fst(84,4-84,48)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.eqtype)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.IntegerIntervals.fst(84,4-84,48)
                    (= @x3 (FStar.IntegerIntervals.under @x0))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.IntegerIntervals.fst(84,4-84,48)
                    (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x0 @x2)))
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.IntegerIntervals.fst(84,4-84,48)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.IntegerIntervals.fst(82,52-82,53)
                    (or
                     label_3
                     ;; def=Prims.fst(642,18-642,24); use=FStar.IntegerIntervals.fst(84,4-84,48)
                     (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.IntegerIntervals.fst(82,52-82,53)
                    (or
                     label_4
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.IntegerIntervals.fst(84,4-84,48)
                     (<
                      (BoxInt_proj_0 @x2)
                      (BoxInt_proj_0
                       (FStar.Seq.Base.length U_zero (FStar.IntegerIntervals.under @x0) @x1))))))
                  :qid @query.3))))
              :qid @query.2)))))
         :qid @query.1))
       ;; def=FStar.IntegerIntervals.fst(84,4-84,48); use=FStar.IntegerIntervals.fst(84,4-84,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
           ;; def=Prims.fst(642,18-642,24); use=FStar.IntegerIntervals.fst(84,46-84,47)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.IntegerIntervals.fst(84,46-84,47)
           (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0)))
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.IntegerIntervals.fst(84,34-84,41)
          (or
           label_5
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.IntegerIntervals.fst(84,46-84,47)
           (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x0 @x1))))
         :qid @query.4))
       ;; def=Prims.fst(419,66-419,102); use=FStar.IntegerIntervals.fst(84,4-84,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_arrow_228eb393a9eb9a40ceba40f3bf06b6f8 @x0))
           ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.IntegerIntervals.fst(84,4-84,48)
           (= (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0) @x1))
          ;; def=Prims.fst(419,66-419,102); use=FStar.IntegerIntervals.fst(84,4-84,48)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Seq.Base.seq U_zero (FStar.IntegerIntervals.under @x0)))
              ;; def=FStar.IntegerIntervals.fst(80,4-84,48); use=FStar.IntegerIntervals.fst(84,4-84,48)
              (=
               (FStar.Seq.Base.init
                U_zero
                (FStar.IntegerIntervals.under @x0)
                @x0
                (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0))
               @x2))
             ;; def=FStar.IntegerIntervals.fst(81,7-82,58); use=FStar.IntegerIntervals.fst(84,4-84,48)
             (and
              ;; def=FStar.IntegerIntervals.fst(81,7-81,34); use=FStar.IntegerIntervals.fst(84,4-84,48)
              (or
               label_6
               ;; def=FStar.IntegerIntervals.fst(81,7-81,34); use=FStar.IntegerIntervals.fst(84,4-84,48)
               (=
                (FStar.Seq.Base.length
                 U_zero
                 (FStar.IntegerIntervals.under @x0)
                 (FStar.Seq.Base.init
                  U_zero
                  (FStar.IntegerIntervals.under @x0)
                  @x0
                  (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0)))
                @x0))
              ;; def=FStar.IntegerIntervals.fst(82,7-82,58); use=FStar.IntegerIntervals.fst(84,4-84,48)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (FStar.IntegerIntervals.under @x0))
                 ;; def=FStar.IntegerIntervals.fst(82,29-82,57); use=FStar.IntegerIntervals.fst(84,4-84,48)
                 (or
                  label_7
                  ;; def=FStar.IntegerIntervals.fst(82,29-82,57); use=FStar.IntegerIntervals.fst(84,4-84,48)
                  (=
                   (FStar.Seq.Base.index
                    U_zero
                    (FStar.IntegerIntervals.under @x0)
                    (FStar.Seq.Base.init
                     U_zero
                     (FStar.IntegerIntervals.under @x0)
                     @x0
                     (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0))
                    @x3)
                   @x3)))
                :qid @query.7))))
            :qid @query.6)))
         :qid @query.5))))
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

; QUERY ID: (FStar.IntegerIntervals.indices_seq, 1)
; STATUS: unsat
