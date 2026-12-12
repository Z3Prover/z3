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
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Permutation.index_fun (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
; _: under (length s) -> under (length s)
(declare-fun Tm_arrow_1ffe7b8a81a94cc137892ec25965664e (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
; interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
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
; Equation for FStar.Seq.Permutation.index_fun
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,4-39,13); use=FStar.Seq.Permutation.fsti(39,4-39,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Permutation.index_fun @u0 @x1 @x2)
     (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2))
    :pattern ((FStar.Seq.Permutation.index_fun @u0 @x1 @x2))
    :qid equation_FStar.Seq.Permutation.index_fun))
  :named equation_FStar.Seq.Permutation.index_fun))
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
; kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
  :named kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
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
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,4-39,13); use=FStar.Seq.Permutation.fsti(39,4-39,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.index_fun @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Seq.Permutation.index_fun @u0 @x1 @x2))
    :qid typing_FStar.Seq.Permutation.index_fun))
  :named typing_FStar.Seq.Permutation.index_fun))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_dbdd05afc573883e1e44c3538c984710 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(26,7-26,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(26,7-26,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Seq.Permutation.fst(26,7-26,8)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (FStar.Seq.Base.length @u2 @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; haseq for Tm_refine_dbdd05afc573883e1e44c3538c984710
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(26,7-26,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2))))
    :qid haseqTm_refine_dbdd05afc573883e1e44c3538c984710))
  :named haseqTm_refine_dbdd05afc573883e1e44c3538c984710))



; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0).
;   (* - Could not prove post-condition *)
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 ==>
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;           (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))) /\
;           (x <> y ==>
;             FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))))) /\
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;         (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;         (i >= 0 /\ i < FStar.Seq.Base.length s0 ==>
;           FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i) /\
;         (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             i == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                 f i == any_result ==>
;                 FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) (f i) ==>
;                 f i >= 0 /\ f i < FStar.Seq.Base.length s1))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_permutation’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___22))
       (HasType @x1 (FStar.Seq.Base.seq uu___22 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___22 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___22 @x0 @x1)))
      ;; def=FStar.Seq.Permutation.fst(24,2-28,43); use=FStar.Seq.Permutation.fst(24,2-28,43)
      (and
       (implies
        ;; def=FStar.Seq.Permutation.fst(24,2-24,32); use=FStar.Seq.Permutation.fst(24,2-24,32)
        (= (FStar.Seq.Base.length uu___22 @x0 @x1) (FStar.Seq.Base.length uu___22 @x0 @x2))
        ;; def=FStar.Seq.Permutation.fst(24,2-26,24); use=FStar.Seq.Permutation.fst(24,2-26,24)
        (forall ((@x4 Term))
         (! (implies
           (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1)))
           ;; def=FStar.Seq.Permutation.fst(25,12-26,23); use=FStar.Seq.Permutation.fst(25,12-26,23)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1)))
              ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fst(25,12-26,23)
              (and
               (implies
                ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(26,7-26,8)
                (=
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1))
                 (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___22 @x0 @x1))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(26,7-26,8)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(26,7-26,8)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(26,7-26,8)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1))))))
               (implies
                (and
                 ;; def=FStar.Seq.Permutation.fst(26,2-26,8); use=FStar.Seq.Permutation.fst(26,2-26,8)
                 (not (= @x4 @x5))
                 ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(26,2-26,23)
                 (=
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1))
                  (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___22 @x0 @x1)))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(39,53-39,73)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(26,2-26,23)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(26,2-26,23)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Seq.Permutation.fst(24,2-26,24); use=FStar.Seq.Permutation.fst(24,2-26,24)
        (and
         ;; def=FStar.Seq.Permutation.fst(24,2-24,32); use=FStar.Seq.Permutation.fst(24,2-24,32)
         (= (FStar.Seq.Base.length uu___22 @x0 @x1) (FStar.Seq.Base.length uu___22 @x0 @x2))
         ;; def=FStar.Seq.Permutation.fst(25,2-26,24); use=FStar.Seq.Permutation.fst(25,2-26,24)
         (forall ((@x4 Term) (@x5 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1)))
             (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1)))
             ;; def=FStar.Seq.Permutation.fst(26,2-26,8); use=FStar.Seq.Permutation.fst(26,2-26,8)
             (not (= @x4 @x5)))
            ;; def=FStar.Seq.Permutation.fst(26,13-26,23); use=FStar.Seq.Permutation.fst(26,13-26,23)
            (not (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
           :qid @query.3)))
        ;; def=FStar.Seq.Permutation.fst(24,2-28,43); use=FStar.Seq.Permutation.fst(24,2-28,43)
        (forall ((@x4 Term))
         (! (implies
           (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___22 @x0 @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(27,2-28,43)
           (and
            (implies
             ;; def=FStar.Seq.Permutation.fst(27,17-27,34); use=FStar.Seq.Permutation.fst(28,40-28,41)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(28,40-28,41)
              (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Seq.Permutation.fst(27,17-27,34); use=FStar.Seq.Permutation.fst(28,40-28,41)
              (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length uu___22 @x0 @x1))))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(28,40-28,41)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(28,40-28,41)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                (BoxInt 0)
                (FStar.Seq.Base.length uu___22 @x0 @x1)
                @x4))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(27,2-28,43)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___22 @x0 @x1))
                ;; def=FStar.Seq.Permutation.fst(27,2-28,43); use=FStar.Seq.Permutation.fst(27,2-28,43)
                (= @x4 @x5))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(27,2-28,43)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType
                    @x6
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___22 @x0 @x1)))
                   ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Permutation.fst(28,28-28,42)
                   (= (ApplyTT @x3 @x4) @x6)
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(28,37-28,42)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.Seq.Base.length uu___22 @x0 @x1)
                     (ApplyTT @x3 @x4))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(28,37-28,42)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(28,37-28,42)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(28,37-28,42)
                    (>= (BoxInt_proj_0 (ApplyTT @x3 @x4)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(28,37-28,42)
                   (or
                    label_5
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(28,37-28,42)
                    (<
                     (BoxInt_proj_0 (ApplyTT @x3 @x4))
                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___22 @x0 @x2))))))
                 :qid @query.6)))
              :qid @query.5))))
          :qid @query.4)))))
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

; QUERY ID: (FStar.Seq.Permutation.is_permutation, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.unit () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___190 () Universe)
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
 (! ;; def=FStar.Seq.Permutation.fsti(46,4-54,52); use=FStar.Seq.Permutation.fsti(46,4-46,9)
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
(declare-fun Tm_refine_dbdd05afc573883e1e44c3538c984710 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fsti(51,18-51,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fsti(51,18-51,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Seq.Permutation.fsti(51,18-51,19)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (FStar.Seq.Base.length @u2 @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; haseq for Tm_refine_dbdd05afc573883e1e44c3538c984710
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fsti(51,18-51,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2))))
    :qid haseqTm_refine_dbdd05afc573883e1e44c3538c984710))
  :named haseqTm_refine_dbdd05afc573883e1e44c3538c984710))



; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 ==>
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;           (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))) /\
;           (x <> y ==>
;             FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))))) /\
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;         (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         {:pattern f x; f y}
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;         (i >= 0 /\ i < FStar.Seq.Base.length s0 ==>
;           FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i) /\
;         (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             i == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                 f i == any_result ==>
;                 FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) (f i) ==>
;                 f i >= 0 /\ f i < FStar.Seq.Base.length s1))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Permutation.reveal_is_permutation’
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
   ;; def=FStar.Seq.Permutation.fsti(45,0-54,52); use=FStar.Seq.Permutation.fsti(45,0-54,52)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___190))
       (HasType @x1 (FStar.Seq.Base.seq uu___190 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___190 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___190 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Seq.Permutation.fsti(48,11-54,51); use=FStar.Seq.Permutation.fsti(48,11-54,51)
      (and
       (implies
        ;; def=FStar.Seq.Permutation.fsti(48,11-48,41); use=FStar.Seq.Permutation.fsti(48,11-48,41)
        (= (FStar.Seq.Base.length uu___190 @x0 @x1) (FStar.Seq.Base.length uu___190 @x0 @x2))
        ;; def=FStar.Seq.Permutation.fsti(48,11-51,35); use=FStar.Seq.Permutation.fsti(48,11-51,35)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
           ;; def=FStar.Seq.Permutation.fsti(50,21-51,34); use=FStar.Seq.Permutation.fsti(50,21-51,34)
           (forall ((@x6 Term))
            (! (implies
              (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
              ;; def=FStar.Seq.Permutation.fsti(39,29-51,19); use=FStar.Seq.Permutation.fsti(50,21-51,34)
              (and
               (implies
                ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fsti(51,18-51,19)
                (=
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1))
                 (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___190 @x0 @x1))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(51,18-51,19)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(51,18-51,19)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(51,18-51,19)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1))))))
               (implies
                (and
                 ;; def=FStar.Seq.Permutation.fsti(51,13-51,19); use=FStar.Seq.Permutation.fsti(51,13-51,19)
                 (not (= @x5 @x6))
                 ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fsti(51,13-51,34)
                 (=
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1))
                  (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___190 @x0 @x1)))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(39,53-39,73)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(51,13-51,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(51,13-51,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Seq.Permutation.fsti(48,11-51,35); use=FStar.Seq.Permutation.fsti(48,11-51,35)
        (and
         ;; def=FStar.Seq.Permutation.fsti(48,11-48,41); use=FStar.Seq.Permutation.fsti(48,11-48,41)
         (= (FStar.Seq.Base.length uu___190 @x0 @x1) (FStar.Seq.Base.length uu___190 @x0 @x2))
         ;; def=FStar.Seq.Permutation.fsti(50,11-51,35); use=FStar.Seq.Permutation.fsti(50,11-51,35)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
             (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
             ;; def=FStar.Seq.Permutation.fsti(51,13-51,19); use=FStar.Seq.Permutation.fsti(51,13-51,19)
             (not (= @x5 @x6)))
            ;; def=FStar.Seq.Permutation.fsti(51,24-51,34); use=FStar.Seq.Permutation.fsti(51,24-51,34)
            (not (= (ApplyTT @x3 @x5) (ApplyTT @x3 @x6))))
           :pattern ((ApplyTT @x3 @x5) (ApplyTT @x3 @x6))
           :qid @query.3)))
        ;; def=FStar.Seq.Permutation.fsti(48,11-54,51); use=FStar.Seq.Permutation.fsti(48,11-54,51)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___190 @x0 @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fsti(53,11-54,51)
           (and
            (implies
             ;; def=FStar.Seq.Permutation.fsti(53,26-53,43); use=FStar.Seq.Permutation.fsti(54,48-54,49)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fsti(54,48-54,49)
              (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Seq.Permutation.fsti(53,26-53,43); use=FStar.Seq.Permutation.fsti(54,48-54,49)
              (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___190 @x0 @x1))))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fsti(54,48-54,49)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fsti(54,48-54,49)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                (BoxInt 0)
                (FStar.Seq.Base.length uu___190 @x0 @x1)
                @x5))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fsti(53,11-54,51)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___190 @x0 @x1))
                ;; def=FStar.Seq.Permutation.fsti(53,11-54,51); use=FStar.Seq.Permutation.fsti(53,11-54,51)
                (= @x5 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fsti(53,11-54,51)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
                   ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Permutation.fsti(54,36-54,50)
                   (= (ApplyTT @x3 @x5) @x7)
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.Seq.Base.length uu___190 @x0 @x1)
                     (ApplyTT @x3 @x5))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                    (>= (BoxInt_proj_0 (ApplyTT @x3 @x5)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                   (or
                    label_5
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fsti(54,45-54,50)
                    (<
                     (BoxInt_proj_0 (ApplyTT @x3 @x5))
                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___190 @x0 @x2))))))
                 :qid @query.6)))
              :qid @query.5))))
          :qid @query.4)))))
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

; QUERY ID: (FStar.Seq.Permutation.reveal_is_permutation, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.is_permutation (Universe Term Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Seq.Permutation.is_permutation; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fst(23,4-23,18); use=FStar.Seq.Permutation.fst(23,4-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Permutation.index_fun @u0 @x1 @x2)))
     (HasType (FStar.Seq.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Seq.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.is_permutation))
  :named typing_FStar.Seq.Permutation.is_permutation))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
; free var typing
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! ;; def=Prims.fst(186,11-186,16); use=Prims.fst(186,11-186,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_imp @x0 @x1) Prims.prop))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid typing_Prims.l_imp))
  :named typing_Prims.l_imp))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___190 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; y: under (length s0) -> Prims.GTot prop
(declare-fun Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 (Universe Term Term) Term)
; kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,49); use=FStar.Seq.Permutation.fst(25,12-25,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,49); use=FStar.Seq.Permutation.fst(25,12-25,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u2 @x3 @x4)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
; interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,49); use=FStar.Seq.Permutation.fst(25,12-25,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Permutation.fsti(39,29-39,49); use=FStar.Seq.Permutation.fst(25,12-25,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
(declare-fun Tm_abs_04b76f3634391c3feb27995f38b47b63 (Universe Term Term Term Term) Term)
; typing_Tm_abs_04b76f3634391c3feb27995f38b47b63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(25,12-26,23); use=FStar.Seq.Permutation.fst(25,12-26,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_04b76f3634391c3feb27995f38b47b63 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2))
    :pattern ((Tm_abs_04b76f3634391c3feb27995f38b47b63 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_04b76f3634391c3feb27995f38b47b63))
  :named typing_Tm_abs_04b76f3634391c3feb27995f38b47b63))
; interpretation_Tm_abs_04b76f3634391c3feb27995f38b47b63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(25,12-26,23); use=FStar.Seq.Permutation.fst(25,12-26,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_04b76f3634391c3feb27995f38b47b63 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_disEquality
        (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3))
        @x4
        @x0))
      (Prims.b2t
       (Prims.op_disEquality
        (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3))
        (ApplyTT @x5 @x4)
        (ApplyTT @x5 @x0)))))
    :pattern ((ApplyTT (Tm_abs_04b76f3634391c3feb27995f38b47b63 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_04b76f3634391c3feb27995f38b47b63))
  :named interpretation_Tm_abs_04b76f3634391c3feb27995f38b47b63))

(declare-fun Tm_abs_fdf7938ee3492389f5813f10013c7ae8 (Universe Term Term Term) Term)
; typing_Tm_abs_fdf7938ee3492389f5813f10013c7ae8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(25,12-26,23); use=FStar.Seq.Permutation.fst(25,12-26,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u0 @x1 @x2 @x3)
     (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2))
    :pattern ((Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_fdf7938ee3492389f5813f10013c7ae8))
  :named typing_Tm_abs_fdf7938ee3492389f5813f10013c7ae8))
; interpretation_Tm_abs_fdf7938ee3492389f5813f10013c7ae8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(25,12-26,23); use=FStar.Seq.Permutation.fst(25,12-26,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3))
      (Tm_abs_04b76f3634391c3feb27995f38b47b63 @u1 @x2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_fdf7938ee3492389f5813f10013c7ae8))
  :named interpretation_Tm_abs_fdf7938ee3492389f5813f10013c7ae8))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(25,2-26,24); use=FStar.Seq.Permutation.fst(25,2-26,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2))
       (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Permutation.fst(25,2-26,24); use=FStar.Seq.Permutation.fst(25,2-26,24)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2)))
         (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2)))
         ;; def=FStar.Seq.Permutation.fst(26,2-26,8); use=FStar.Seq.Permutation.fst(26,2-26,8)
         (not (= @x4 @x5)))
        ;; def=FStar.Seq.Permutation.fst(26,13-26,23); use=FStar.Seq.Permutation.fst(26,13-26,23)
        (not (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
       :qid l_quant_interp_343f7672484c570f73c776740766f425.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2))
        (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_343f7672484c570f73c776740766f425))
  :named l_quant_interp_343f7672484c570f73c776740766f425))



; i: nat{i < length s0} -> Prims.GTot prop
(declare-fun Tm_arrow_98b2aa81df8f092c2c451b772450f751 (Universe Term Term) Term)
; kinding_Tm_arrow_98b2aa81df8f092c2c451b772450f751
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,10-27,36); use=FStar.Seq.Permutation.fst(27,10-27,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
  :named kinding_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,10-27,36); use=FStar.Seq.Permutation.fst(27,10-27,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u2 @x3 @x4)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
; interpretation_Tm_arrow_98b2aa81df8f092c2c451b772450f751
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,10-27,36); use=FStar.Seq.Permutation.fst(27,10-27,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Permutation.fst(27,10-27,36); use=FStar.Seq.Permutation.fst(27,10-27,36)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_98b2aa81df8f092c2c451b772450f751.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_98b2aa81df8f092c2c451b772450f751))
(declare-fun Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b (Universe Term Term Term Term) Term)
; typing_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,2-28,43); use=FStar.Seq.Permutation.fst(27,2-28,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_98b2aa81df8f092c2c451b772450f751 @u0 @x1 @x2))
    :pattern ((Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b))
  :named typing_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b))
; interpretation_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,2-28,43); use=FStar.Seq.Permutation.fst(27,2-28,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u1
      @x2
      (FStar.Seq.Base.index @u1 @x2 @x3 @x0)
      (FStar.Seq.Base.index @u1 @x2 @x4 (ApplyTT @x5 @x0))))
    :pattern ((ApplyTT (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b))
  :named interpretation_Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(27,2-28,43); use=FStar.Seq.Permutation.fst(27,2-28,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)
       (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Seq.Permutation.fst(27,2-28,43); use=FStar.Seq.Permutation.fst(27,2-28,43)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
        ;; def=FStar.Seq.Permutation.fst(28,6-28,42); use=FStar.Seq.Permutation.fst(28,6-28,42)
        (=
         (FStar.Seq.Base.index @u0 @x1 @x2 @x5)
         (FStar.Seq.Base.index @u0 @x1 @x3 (ApplyTT @x4 @x5))))
       :qid l_quant_interp_b2ba53e4cca80173dc16e485f48cee0c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)
        (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_b2ba53e4cca80173dc16e485f48cee0c))
  :named l_quant_interp_b2ba53e4cca80173dc16e485f48cee0c))

; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.Seq.Permutation.is_permutation s0 s1 f <==>
;           FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;           (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;               (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;               {:pattern f x; f y}
;               x <> y ==> f x <> f y) /\
;           (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;               {:pattern FStar.Seq.Base.index s1 (f i)}
;               FStar.Seq.Base.index s0 i == FStar.Seq.Base.index s1 (f i))) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1) /\
;         (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;             (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;             x <> y ==> f x <> f y) /\
;         (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             FStar.Seq.Base.index s0 i == FStar.Seq.Base.index s1 (f i)) ==
;         FStar.Seq.Permutation.is_permutation s0 s1 f ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_is_permutation’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___190))
       (HasType @x1 (FStar.Seq.Base.seq uu___190 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___190 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___190 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(31,4-31,61)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Seq.Permutation.fsti(46,10-54,52); use=FStar.Seq.Permutation.fst(31,4-31,61)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fsti(46,10-54,52); use=FStar.Seq.Permutation.fst(31,4-31,61)
               (iff
                ;; def=FStar.Seq.Permutation.fsti(46,11-46,33); use=FStar.Seq.Permutation.fst(31,4-31,61)
                (Valid
                 ;; def=FStar.Seq.Permutation.fsti(46,11-46,33); use=FStar.Seq.Permutation.fst(31,4-31,61)
                 (FStar.Seq.Permutation.is_permutation uu___190 @x0 @x1 @x2 @x3))
                ;; def=FStar.Seq.Permutation.fsti(48,11-54,51); use=FStar.Seq.Permutation.fst(31,4-31,61)
                (and
                 ;; def=FStar.Seq.Permutation.fsti(48,11-48,41); use=FStar.Seq.Permutation.fst(31,4-31,61)
                 (=
                  (FStar.Seq.Base.length uu___190 @x0 @x1)
                  (FStar.Seq.Base.length uu___190 @x0 @x2))
                 ;; def=FStar.Seq.Permutation.fsti(50,11-51,35); use=FStar.Seq.Permutation.fst(31,4-31,61)
                 (forall ((@x6 Term) (@x7 Term))
                  (! (implies
                    (and
                     (HasType
                      @x6
                      (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
                     (HasType
                      @x7
                      (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1)))
                     ;; def=FStar.Seq.Permutation.fsti(51,13-51,19); use=FStar.Seq.Permutation.fst(31,4-31,61)
                     (not (= @x6 @x7)))
                    ;; def=FStar.Seq.Permutation.fsti(51,24-51,34); use=FStar.Seq.Permutation.fst(31,4-31,61)
                    (not (= (ApplyTT @x3 @x6) (ApplyTT @x3 @x7))))
                   :pattern ((ApplyTT @x3 @x6) (ApplyTT @x3 @x7))
                   :qid @query.3))
                 ;; def=FStar.Seq.Permutation.fsti(53,11-54,51); use=FStar.Seq.Permutation.fst(31,4-31,61)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___190 @x0 @x1))
                    ;; def=FStar.Seq.Permutation.fsti(54,14-54,50); use=FStar.Seq.Permutation.fst(31,4-31,61)
                    (=
                     (FStar.Seq.Base.index uu___190 @x0 @x1 @x6)
                     (FStar.Seq.Base.index uu___190 @x0 @x2 (ApplyTT @x3 @x6))))
                   :pattern ((FStar.Seq.Base.index uu___190 @x0 @x2 (ApplyTT @x3 @x6)))
                   :qid @query.4))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(31,4-31,61)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Seq.Permutation.fst(31,4-31,17)
             (=
              (Prims.l_and
               (Prims.l_and
                (Prims.eq2
                 U_zero
                 Prims.nat
                 (FStar.Seq.Base.length uu___190 @x0 @x1)
                 (FStar.Seq.Base.length uu___190 @x0 @x2))
                (Prims.l_Forall
                 U_zero
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___190 @x0 @x1))
                 (Tm_abs_fdf7938ee3492389f5813f10013c7ae8 uu___190 @x0 @x1 @x3)))
               (Prims.l_Forall
                U_zero
                (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___190 @x0 @x1)
                (Tm_abs_9fa1d4fec76e4c80fab5e12d1b24e17b uu___190 @x0 @x1 @x2 @x3)))
              (FStar.Seq.Permutation.is_permutation uu___190 @x0 @x1 @x2 @x3)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(31,4-31,61)
             (ApplyTT @x4 @x5)))
           :qid @query.5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.reveal_is_permutation, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___206 () Universe)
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
 (! ;; def=FStar.Seq.Permutation.fst(34,4-41,52); use=FStar.Seq.Permutation.fst(42,5-42,34)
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
(declare-fun Tm_refine_dbdd05afc573883e1e44c3538c984710 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(42,5-42,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(42,5-42,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Seq.Permutation.fst(42,5-42,34)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (FStar.Seq.Base.length @u2 @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; haseq for Tm_refine_dbdd05afc573883e1e44c3538c984710
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(42,5-42,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2))))
    :qid haseqTm_refine_dbdd05afc573883e1e44c3538c984710))
  :named haseqTm_refine_dbdd05afc573883e1e44c3538c984710))



; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 ==>
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;           (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))) /\
;           (x <> y ==>
;             FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))))) /\
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;         (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;         (i >= 0 /\ i < FStar.Seq.Base.length s0 ==>
;           FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i) /\
;         (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             i == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                 f i == any_result ==>
;                 FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) (f i) ==>
;                 f i >= 0 /\ f i < FStar.Seq.Base.length s1))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_is_permutation_nopats’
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
       (HasType @x0 (Tm_type uu___206))
       (HasType @x1 (FStar.Seq.Base.seq uu___206 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___206 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___206 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Seq.Permutation.fst(36,11-41,51); use=FStar.Seq.Permutation.fst(42,5-42,34)
      (and
       (implies
        ;; def=FStar.Seq.Permutation.fst(36,11-36,41); use=FStar.Seq.Permutation.fst(42,5-42,34)
        (= (FStar.Seq.Base.length uu___206 @x0 @x1) (FStar.Seq.Base.length uu___206 @x0 @x2))
        ;; def=FStar.Seq.Permutation.fst(36,11-38,46); use=FStar.Seq.Permutation.fst(42,5-42,34)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1)))
           ;; def=FStar.Seq.Permutation.fst(38,21-38,45); use=FStar.Seq.Permutation.fst(42,5-42,34)
           (forall ((@x6 Term))
            (! (implies
              (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1)))
              ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fst(42,5-42,34)
              (and
               (implies
                ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(42,5-42,34)
                (=
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1))
                 (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___206 @x0 @x1))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(38,29-38,30)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1))))))
               (implies
                (and
                 ;; def=FStar.Seq.Permutation.fst(38,24-38,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
                 (not (= @x5 @x6))
                 ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(42,5-42,34)
                 (=
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1))
                  (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___206 @x0 @x1)))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(39,53-39,73)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Seq.Permutation.fst(36,11-38,46); use=FStar.Seq.Permutation.fst(42,5-42,34)
        (and
         ;; def=FStar.Seq.Permutation.fst(36,11-36,41); use=FStar.Seq.Permutation.fst(42,5-42,34)
         (= (FStar.Seq.Base.length uu___206 @x0 @x1) (FStar.Seq.Base.length uu___206 @x0 @x2))
         ;; def=FStar.Seq.Permutation.fst(38,11-38,46); use=FStar.Seq.Permutation.fst(42,5-42,34)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1)))
             (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1)))
             ;; def=FStar.Seq.Permutation.fst(38,24-38,30); use=FStar.Seq.Permutation.fst(42,5-42,34)
             (not (= @x5 @x6)))
            ;; def=FStar.Seq.Permutation.fst(38,35-38,45); use=FStar.Seq.Permutation.fst(42,5-42,34)
            (not (= (ApplyTT @x3 @x5) (ApplyTT @x3 @x6))))
           :qid @query.3)))
        ;; def=FStar.Seq.Permutation.fst(36,11-41,51); use=FStar.Seq.Permutation.fst(42,5-42,34)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___206 @x0 @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(42,5-42,34)
           (and
            (implies
             ;; def=FStar.Seq.Permutation.fst(40,26-40,43); use=FStar.Seq.Permutation.fst(42,5-42,34)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(42,5-42,34)
              (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Seq.Permutation.fst(40,26-40,43); use=FStar.Seq.Permutation.fst(42,5-42,34)
              (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___206 @x0 @x1))))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(41,48-41,49)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(42,5-42,34)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                (BoxInt 0)
                (FStar.Seq.Base.length uu___206 @x0 @x1)
                @x5))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(42,5-42,34)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___206 @x0 @x1))
                ;; def=FStar.Seq.Permutation.fst(40,11-41,51); use=FStar.Seq.Permutation.fst(42,5-42,34)
                (= @x5 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(42,5-42,34)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___206 @x0 @x1)))
                   ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Permutation.fst(42,5-42,34)
                   (= (ApplyTT @x3 @x5) @x7)
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(42,5-42,34)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.Seq.Base.length uu___206 @x0 @x1)
                     (ApplyTT @x3 @x5))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(42,5-42,34)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(41,45-41,50)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(42,5-42,34)
                    (>= (BoxInt_proj_0 (ApplyTT @x3 @x5)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(41,45-41,50)
                   (or
                    label_5
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(42,5-42,34)
                    (<
                     (BoxInt_proj_0 (ApplyTT @x3 @x5))
                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___206 @x0 @x2))))))
                 :qid @query.6)))
              :qid @query.5))))
          :qid @query.4)))))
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

; QUERY ID: (FStar.Seq.Permutation.reveal_is_permutation_nopats, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Equation for FStar.Seq.Base.cons
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2) @x3))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.cons))
  :named equation_FStar.Seq.Base.cons))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; haseq for Tm_refine_2de20c066034c13bf76e9c0b94f4806c
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))))
    :qid haseqTm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named haseqTm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(134,13-134,14); use=Prims.fst(134,40-134,41)
      (Valid
       ;; def=Prims.fst(134,13-134,14); use=Prims.fst(134,40-134,41)
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x2)))
    :qid refinement_interpretation_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_interpretation_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.cons @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.cons))
  :named typing_FStar.Seq.Base.cons))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype)
;   (s0: FStar.Seq.Base.seq a)
;   (x: a)
;   (s1: FStar.Seq.Base.seq a)
;   (j: Prims.nat).
;   (forall (_: Prims.squash (j < FStar.Seq.Base.length (FStar.Seq.Base.append s0 s1))).
;       (* - Could not prove post-condition *)
;       forall (b: FStar.Seq.Base.seq a).
;         FStar.Seq.Base.append s0 (FStar.Seq.Base.cons x s1) == b ==>
;         (forall (b: FStar.Seq.Base.seq a).
;             FStar.Seq.Base.append s0 s1 == b ==>
;             (forall (b: Prims.nat).
;                 FStar.Seq.Base.length s0 == b ==>
;                 (forall (k: Prims.pure_post Prims.prop).
;                     (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                     (j < b == true ==>
;                       j < FStar.Seq.Base.length b /\
;                       (forall (any_result: Prims.nat).
;                           j == any_result ==>
;                           (forall (any_result: a).
;                               FStar.Seq.Base.index b j == any_result ==> j < FStar.Seq.Base.length b
;                           ))) /\
;                     (~(j < b = true) ==>
;                       (forall (b: Prims.bool).
;                           j < b == b ==>
;                           j < FStar.Seq.Base.length b /\
;                           (forall (any_result: Prims.nat).
;                               j == any_result ==>
;                               (forall (any_result: a).
;                                   FStar.Seq.Base.index b j == any_result ==>
;                                   j + 1 >= 0 /\ j + 1 < FStar.Seq.Base.length b)))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       j < FStar.Seq.Base.length (FStar.Seq.Base.append s0 s1) /\
;       (forall (pure_result: Prims.unit).
;           (match j < FStar.Seq.Base.length s0 with
;             | true ->
;               FStar.Seq.Base.index (FStar.Seq.Base.append s0 s1) j ==
;               FStar.Seq.Base.index (FStar.Seq.Base.append s0 (FStar.Seq.Base.cons x s1)) j
;             | _ ->
;               FStar.Seq.Base.index (FStar.Seq.Base.append s0 s1) j ==
;               FStar.Seq.Base.index (FStar.Seq.Base.append s0 (FStar.Seq.Base.cons x s1)) (j + 1)) ==>
;           p pure_result) ==>
;       (forall (b: Prims.nat).
;           FStar.Seq.Base.length (FStar.Seq.Base.append s0 s1) == b ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (j < b == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;               (~(j < b = true) ==>
;                 (forall (b: Prims.bool).
;                     j < b == b ==> (forall (any_result: Prims.unit). k any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split3_index’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Seq.Permutation.fst(54,3-56,11); use=FStar.Seq.Permutation.fst(54,3-56,11)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (Prims.squash
            (Prims.b2t
             (Prims.op_LessThan
              @x4
              (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x1 @x3))))))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
              ;; def=FStar.Seq.Permutation.fst(48,10-48,43); use=FStar.Seq.Permutation.fst(54,3-56,11)
              (= (FStar.Seq.Base.append U_zero @x0 @x1 (FStar.Seq.Base.cons U_zero @x0 @x2 @x3)) @x6))
             ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
                 ;; def=FStar.Seq.Permutation.fst(49,10-49,31); use=FStar.Seq.Permutation.fst(54,3-56,11)
                 (= (FStar.Seq.Base.append U_zero @x0 @x1 @x3) @x7))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Prims.nat)
                    ;; def=FStar.Seq.Permutation.fst(50,10-50,27); use=FStar.Seq.Permutation.fst(54,3-56,11)
                    (= (FStar.Seq.Base.length U_zero @x0 @x1) @x8))
                   ;; def=FStar.Seq.Permutation.fst(54,3-56,11); use=FStar.Seq.Permutation.fst(54,3-56,11)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (Prims.pure_post U_zero Prims.prop))
                       ;; def=Prims.fst(368,29-368,90); use=FStar.Seq.Permutation.fst(54,3-56,11)
                       (forall ((@x10 Term))
                        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                          (ApplyTT @x9 @x10))
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.6)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(54,3-56,11)
                      (and
                       (implies
                        ;; def=FStar.Seq.Permutation.fst(51,9-51,14); use=FStar.Seq.Permutation.fst(54,3-56,11)
                        (= (Prims.op_LessThan @x4 @x8) (BoxBool true))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                        (and
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(51,33-51,34)
                         (or
                          label_1
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(54,3-56,11)
                          (<
                           (BoxInt_proj_0 @x4)
                           (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.nat)
                             ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Permutation.fst(54,3-56,11)
                             (= @x4 @x10))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 @x0)
                                ;; def=Prims.fst(160,41-160,42); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                (= (FStar.Seq.Base.index U_zero @x0 @x7 @x4) @x11))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(51,50-51,51)
                               (or
                                label_2
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                (<
                                 (BoxInt_proj_0 @x4)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x6)))))
                              :qid @query.8)))
                           :qid @query.7))))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(54,3-56,11)
                        (not
                         ;; def=FStar.Seq.Permutation.fst(51,9-51,14); use=FStar.Seq.Permutation.fst(54,3-56,11)
                         (= (Prims.op_LessThan @x4 @x8) (BoxBool true)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.bool)
                            ;; def=FStar.Seq.Permutation.fst(51,9-52,48); use=FStar.Seq.Permutation.fst(54,3-56,11)
                            (= (Prims.op_LessThan @x4 @x8) @x10))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                           (and
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(52,24-52,25)
                            (or
                             label_3
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(54,3-56,11)
                             (<
                              (BoxInt_proj_0 @x4)
                              (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7))))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 Prims.nat)
                                ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                (= @x4 @x11))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType @x12 @x0)
                                   ;; def=Prims.fst(160,41-160,42); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                   (= (FStar.Seq.Base.index U_zero @x0 @x7 @x4) @x12))
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(52,41-52,48)
                                   (or
                                    label_4
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Addition @x4 (BoxInt 1)))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(52,41-52,48)
                                   (or
                                    label_5
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(54,3-56,11)
                                    (<
                                     (BoxInt_proj_0 (Prims.op_Addition @x4 (BoxInt 1)))
                                     (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x6))))))
                                 :qid @query.11)))
                              :qid @query.10))))
                          :qid @query.9)))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Seq.Permutation.fst(46,14-46,47); use=FStar.Seq.Permutation.fst(54,3-56,11)
           (<
            (BoxInt_proj_0 @x4)
            (BoxInt_proj_0
             (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x1 @x3))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(54,3-56,11)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_6 (HasType @x6 Prims.unit))
               (let ((@lb7 (Prims.op_LessThan @x4 (FStar.Seq.Base.length U_zero @x0 @x1))))
                (ite
                 (= @lb7 (BoxBool true))
                 ;; def=FStar.Seq.Permutation.fst(51,20-51,51); use=FStar.Seq.Permutation.fst(54,3-56,11)
                 (or
                  label_7
                  ;; def=FStar.Seq.Permutation.fst(51,20-51,51); use=FStar.Seq.Permutation.fst(54,3-56,11)
                  (=
                   (FStar.Seq.Base.index U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x1 @x3) @x4)
                   (FStar.Seq.Base.index
                    U_zero
                    @x0
                    (FStar.Seq.Base.append U_zero @x0 @x1 (FStar.Seq.Base.cons U_zero @x0 @x2 @x3))
                    @x4)))
                 ;; def=FStar.Seq.Permutation.fst(52,11-52,48); use=FStar.Seq.Permutation.fst(54,3-56,11)
                 (or
                  label_8
                  ;; def=FStar.Seq.Permutation.fst(52,11-52,48); use=FStar.Seq.Permutation.fst(54,3-56,11)
                  (=
                   (FStar.Seq.Base.index U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x1 @x3) @x4)
                   (FStar.Seq.Base.index
                    U_zero
                    @x0
                    (FStar.Seq.Base.append U_zero @x0 @x1 (FStar.Seq.Base.cons U_zero @x0 @x2 @x3))
                    (Prims.op_Addition @x4 (BoxInt 1))))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(54,3-56,11)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(54,3-56,11)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(54,3-56,11)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(54,3-56,11)
                (ApplyTT @x5 @x6)))
             :qid @query.13)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.nat)
              ;; def=FStar.Seq.Permutation.fst(54,8-54,41); use=FStar.Seq.Permutation.fst(54,8-54,41)
              (= (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x1 @x3)) @x6))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(54,3-56,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(54,3-56,11)
                 (forall ((@x8 Term))
                  (! (implies
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(54,3-56,11)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(54,3-56,11)
                     (ApplyTT @x5 @x8))
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(54,3-56,11)
                     (ApplyTT @x7 @x8)))
                   :weight 0
                   :pattern ((ApplyTT @x7 @x8))
                   :qid @query.16)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(54,3-56,11)
                (and
                 (implies
                  ;; def=FStar.Seq.Permutation.fst(55,7-55,12); use=FStar.Seq.Permutation.fst(55,7-55,12)
                  (= (Prims.op_LessThan @x4 @x6) (BoxBool true))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                  (forall ((@x8 Term))
                   (! (implies
                     (HasType @x8 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                      (ApplyTT @x7 @x8)))
                    :qid @query.17)))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(54,3-56,11)
                  (not
                   ;; def=FStar.Seq.Permutation.fst(55,7-55,12); use=FStar.Seq.Permutation.fst(55,7-55,12)
                   (= (Prims.op_LessThan @x4 @x6) (BoxBool true)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(54,3-56,11)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Prims.bool)
                      ;; def=FStar.Seq.Permutation.fst(55,7-56,11); use=FStar.Seq.Permutation.fst(55,7-56,11)
                      (= (Prims.op_LessThan @x4 @x6) @x8))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                     (forall ((@x9 Term))
                      (! (implies
                        (HasType @x9 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(54,3-56,11)
                         (ApplyTT @x7 @x9)))
                       :qid @query.19)))
                    :qid @query.18)))))
               :qid @query.15)))
            :qid @query.14)))
         :qid @query.12))))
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

; QUERY ID: (FStar.Seq.Permutation.split3_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.count (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Seq.Properties.count.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5542e74c2098708b2a57cce4179a9c2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_ddd44b85040d1947cca83550b7e21966 (Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Properties.count; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(71,8-71,13); use=FStar.Seq.Properties.fsti(71,8-71,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.count @x0 @x1 @x2)
     (FStar.Seq.Properties.count.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.Seq.Properties.count @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.Seq.Properties.count.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.count.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.count; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(71,8-71,13); use=FStar.Seq.Properties.fsti(71,8-71,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.Seq.Properties.count.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.Seq.Properties.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.Seq.Properties.count.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.count.fuel_instrumented))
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
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
; Equation for FStar.Seq.Properties.tail
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.tail @u0 @x1 @x2)
     (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 1) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.tail))
  :named equation_FStar.Seq.Properties.tail))
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.count
;;; Fact-ids: Name FStar.Seq.Properties.count; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(71,8-71,13); use=FStar.Seq.Properties.fsti(71,8-71,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq U_zero @x1)))
     (=
      (FStar.Seq.Properties.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int (FStar.Seq.Base.length U_zero @x1 @x3) (BoxInt 0))))
       (ite
        (= @lb4 (BoxBool true))
        (BoxInt 0)
        (let ((@lb5 (Prims.op_Equality @x1 (FStar.Seq.Properties.head U_zero @x1 @x3) @x2)))
         (ite
          (= @lb5 (BoxBool true))
          (Prims.op_Addition
           (BoxInt 1)
           (FStar.Seq.Properties.count.fuel_instrumented
            @u0
            @x1
            @x2
            (FStar.Seq.Properties.tail U_zero @x1 @x3)))
          (FStar.Seq.Properties.count.fuel_instrumented
           @u0
           @x1
           @x2
           (FStar.Seq.Properties.tail U_zero @x1 @x3))))))))
    :weight 0
    :pattern ((FStar.Seq.Properties.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.Seq.Properties.count.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.count.fuel_instrumented))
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
; haseq for Tm_refine_2ba3c396db0f8da46e306c3240572295
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
  :named haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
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
; haseq for Tm_refine_5542e74c2098708b2a57cce4179a9c2e
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
; haseq for Tm_refine_ddd44b85040d1947cca83550b7e21966
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0))))
    :qid haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
  :named haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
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
; Lemma: FStar.Seq.Properties.cons_head_tail
;;; Fact-ids: Name FStar.Seq.Properties.cons_head_tail; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(527,11-527,40); use=FStar.Seq.Properties.fsti(527,11-527,40)
     (=
      @x2
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.cons_head_tail))
  :named lemma_FStar.Seq.Properties.cons_head_tail))
; Lemma: FStar.Seq.Properties.cons_index_slice
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x3)))
     ;; def=FStar.Seq.Properties.fsti(599,11-599,58); use=FStar.Seq.Properties.fsti(599,11-599,58)
     (=
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4)))
    :qid lemma_FStar.Seq.Properties.cons_index_slice))
  :named lemma_FStar.Seq.Properties.cons_index_slice))
; Lemma: FStar.Seq.Properties.lemma_tail_slice
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(279,11-279,52); use=FStar.Seq.Properties.fsti(279,11-279,52)
     (=
      (FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 (BoxInt 1)) @x4)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Properties.lemma_tail_slice))
  :named lemma_FStar.Seq.Properties.lemma_tail_slice))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(595,11-595,16); use=FStar.Seq.Properties.fsti(595,11-595,16)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(595,20-595,33); use=FStar.Seq.Properties.fsti(595,20-595,33)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(596,9-596,17); use=FStar.Seq.Properties.fsti(596,9-596,17)
      (= @x1 (Prims.op_Addition @x2 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2)))
    :qid refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
;;; Fact-ids: Name FStar.Seq.Properties.count; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(71,8-71,13); use=FStar.Seq.Properties.fsti(71,8-71,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq U_zero @x1)))
     (HasType (FStar.Seq.Properties.count.fuel_instrumented @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((FStar.Seq.Properties.count.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.Seq.Properties.count.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.count.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Seq.Properties.count; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(71,8-71,13); use=FStar.Seq.Properties.fsti(71,8-71,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Seq.Base.seq U_zero @x0)))
     (HasType (FStar.Seq.Properties.count @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Properties.count @x0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.count))
  :named typing_FStar.Seq.Properties.count))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.tail @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.tail))
  :named typing_FStar.Seq.Properties.tail))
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; s : s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0} (s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0})
(declare-fun x_b738e480bc5cbda7510da17d75dc9479_2 () Term)
(declare-fun Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,31-59,57); use=FStar.Seq.Permutation.fst(59,31-59,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(59,41-59,54)
      (>
       (BoxInt_proj_0
        (FStar.Seq.Properties.count
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         @x1))
       (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
    :qid refinement_interpretation_Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
  :named refinement_interpretation_Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
; haseq for Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
   (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_3dcfcba4c9420a4566542df2c41e5b4e))
; binder_x_b738e480bc5cbda7510da17d75dc9479_2
;;; Fact-ids: 
(assert
 (! (HasType x_b738e480bc5cbda7510da17d75dc9479_2 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
  :named binder_x_b738e480bc5cbda7510da17d75dc9479_2))
(declare-fun Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,32-74,5); use=FStar.Seq.Permutation.fst(59,32-74,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
  :named refinement_kinding_Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,32-74,5); use=FStar.Seq.Permutation.fst(59,32-74,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x2))
      ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(59,41-59,54)
      (> (BoxInt_proj_0 (FStar.Seq.Properties.count @x2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(65,4-74,5)
      ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(65,4-74,5)
      (Valid
       ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(65,4-74,5)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.Seq.Base.length U_zero @x2 @x1)
        (FStar.Seq.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b738e480bc5cbda7510da17d75dc9479_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
  :named refinement_interpretation_Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
; haseq for Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,32-74,5); use=FStar.Seq.Permutation.fst(59,32-74,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x0 @x1))))
    :qid haseqTm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
  :named haseqTm_refine_f069cfe75550fef7c5f8dc64c2c63f22))
(declare-fun FStar.Seq.Permutation.find (Term Term Term) Term)

(declare-fun Tm_refine_16ab39f0aae2a83d31843aecf5909e2e (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(60,8-64,6); use=FStar.Seq.Permutation.fst(60,8-64,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x0 @x1 @x2)
     (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType
       (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x0 @x1 @x2)
       (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_16ab39f0aae2a83d31843aecf5909e2e))
  :named refinement_kinding_Tm_refine_16ab39f0aae2a83d31843aecf5909e2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(60,8-64,6); use=FStar.Seq.Permutation.fst(60,8-64,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Seq.Base.seq U_zero @x2)
        (FStar.Seq.Base.seq U_zero @x2)))
      ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(63,6-63,67)
      (Valid
       ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(63,6-63,67)
       (FStar.Seq.Base.equal
        U_zero
        @x2
        @x3
        (FStar.Seq.Base.append
         U_zero
         @x2
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Seq.Base.seq U_zero @x2)
          (FStar.Seq.Base.seq U_zero @x2)
          @x1)
         (FStar.Seq.Base.cons
          U_zero
          @x2
          @x4
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Seq.Base.seq U_zero @x2)
           (FStar.Seq.Base.seq U_zero @x2)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_16ab39f0aae2a83d31843aecf5909e2e))
  :named refinement_interpretation_Tm_refine_16ab39f0aae2a83d31843aecf5909e2e))
; haseq for Tm_refine_16ab39f0aae2a83d31843aecf5909e2e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(60,8-64,6); use=FStar.Seq.Permutation.fst(60,8-64,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Seq.Base.seq U_zero @x0)
        (FStar.Seq.Base.seq U_zero @x0)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x0 @x1 @x2))))
    :qid haseqTm_refine_16ab39f0aae2a83d31843aecf5909e2e))
  :named haseqTm_refine_16ab39f0aae2a83d31843aecf5909e2e))
; x: a -> s: (s: seq a {count x s > 0}){length s << length s}   -> Tot (frags: (seq a & seq a){equal s (append (fst frags) (cons x (snd frags)))})
(declare-fun Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7 () Term)
; kinding_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,15-74,5); use=FStar.Seq.Permutation.fst(59,17-74,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
; interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,15-74,5); use=FStar.Seq.Permutation.fst(59,17-74,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7)
     (and
      ;; def=FStar.Seq.Permutation.fst(59,15-74,5); use=FStar.Seq.Permutation.fst(59,17-74,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Permutation.fst(59,15-74,5); use=FStar.Seq.Permutation.fst(59,17-74,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7.2))
      ;; def=FStar.Seq.Permutation.fst(59,15-74,5); use=FStar.Seq.Permutation.fst(59,17-74,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
(declare-fun FStar.Seq.Permutation.find@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,8-59,12); use=FStar.Seq.Permutation.fst(59,8-59,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.Seq.Permutation.find@tok @x0) @x1) @x2)
     (FStar.Seq.Permutation.find @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.Seq.Permutation.find@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.Seq.Permutation.find))
  :named token_correspondence_FStar.Seq.Permutation.find))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,8-59,12); use=FStar.Seq.Permutation.fst(59,8-59,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Seq.Permutation.find@tok Tm_arrow_aca9955ae167cb9a05d6e92507d72cf7))
     ;; def=FStar.Seq.Permutation.fst(59,8-59,12); use=FStar.Seq.Permutation.fst(59,8-59,12)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.Seq.Permutation.find@tok @x1) @x2) @x3)
        (FStar.Seq.Permutation.find @x1 @x2 @x3))
       :pattern ((FStar.Seq.Permutation.find @x1 @x2 @x3))
       :qid function_token_typing_FStar.Seq.Permutation.find.1)))
    :pattern ((ApplyTT @x0 FStar.Seq.Permutation.find@tok))
    :qid function_token_typing_FStar.Seq.Permutation.find))
  :named function_token_typing_FStar.Seq.Permutation.find))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,8-59,12); use=FStar.Seq.Permutation.fst(59,8-59,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_f069cfe75550fef7c5f8dc64c2c63f22 @x0 @x1)))
     (HasType
      (FStar.Seq.Permutation.find @x0 @x1 @x2)
      (Tm_refine_16ab39f0aae2a83d31843aecf5909e2e @x0 @x2 @x1)))
    :pattern ((FStar.Seq.Permutation.find @x0 @x1 @x2))
    :qid typing_FStar.Seq.Permutation.find))
  :named typing_FStar.Seq.Permutation.find))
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

(declare-fun Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8 (Tm_type (U_max U_zero U_zero)))
  :named refinement_kinding_Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(60,8-64,6); use=FStar.Seq.Permutation.fst(65,4-74,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
        (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
      ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(65,4-74,5)
      (Valid
       ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(65,4-74,5)
       (FStar.Seq.Base.equal
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_b738e480bc5cbda7510da17d75dc9479_2
        (FStar.Seq.Base.append
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1)
         (FStar.Seq.Base.cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_157b99e815dc43d99415725267e9c452_1
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
    :qid refinement_interpretation_Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
  :named refinement_interpretation_Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
; haseq for Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq (U_max U_zero U_zero) Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
   (Valid
    (Prims.hasEq
     (U_max U_zero U_zero)
     (FStar.Pervasives.Native.tuple2
      U_zero
      U_zero
      (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
      (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
  :named haseqTm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))


(declare-fun Tm_refine_6e39df58af5e41565b1dda1156be22f6 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6e39df58af5e41565b1dda1156be22f6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6e39df58af5e41565b1dda1156be22f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(59,32-74,5); use=FStar.Seq.Permutation.fst(68,21-68,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6e39df58af5e41565b1dda1156be22f6)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(68,21-68,25)
      (>
       (BoxInt_proj_0
        (FStar.Seq.Properties.count
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         @x1))
       (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,21-68,25)
      ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,21-68,25)
      (Valid
       ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,21-68,25)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.Seq.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
        (FStar.Seq.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b738e480bc5cbda7510da17d75dc9479_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6e39df58af5e41565b1dda1156be22f6))
    :qid refinement_interpretation_Tm_refine_6e39df58af5e41565b1dda1156be22f6))
  :named refinement_interpretation_Tm_refine_6e39df58af5e41565b1dda1156be22f6))
; haseq for Tm_refine_6e39df58af5e41565b1dda1156be22f6
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6e39df58af5e41565b1dda1156be22f6))
   (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_6e39df58af5e41565b1dda1156be22f6))
(declare-fun Tm_refine_e55febafd4c728072aadd1a703c3035b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_e55febafd4c728072aadd1a703c3035b (Tm_type (U_max U_zero U_zero)))
  :named refinement_kinding_Tm_refine_e55febafd4c728072aadd1a703c3035b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(60,8-64,6); use=FStar.Seq.Permutation.fst(68,21-68,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e55febafd4c728072aadd1a703c3035b)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
        (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
      ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(68,21-68,25)
      (Valid
       ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(68,21-68,25)
       (FStar.Seq.Base.equal
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        (FStar.Seq.Properties.tail
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b738e480bc5cbda7510da17d75dc9479_2)
        (FStar.Seq.Base.append
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1)
         (FStar.Seq.Base.cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_157b99e815dc43d99415725267e9c452_1
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e55febafd4c728072aadd1a703c3035b))
    :qid refinement_interpretation_Tm_refine_e55febafd4c728072aadd1a703c3035b))
  :named refinement_interpretation_Tm_refine_e55febafd4c728072aadd1a703c3035b))
; haseq for Tm_refine_e55febafd4c728072aadd1a703c3035b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq (U_max U_zero U_zero) Tm_refine_e55febafd4c728072aadd1a703c3035b))
   (Valid
    (Prims.hasEq
     (U_max U_zero U_zero)
     (FStar.Pervasives.Native.tuple2
      U_zero
      U_zero
      (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
      (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
  :named haseqTm_refine_e55febafd4c728072aadd1a703c3035b))






; Encoding query formula : (FStar.Seq.Properties.count x s > 0 ==> FStar.Seq.Base.length s > 0) /\
; (forall (any_result: s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0}).
;     s == any_result ==>
;     (forall (any_result: a).
;         FStar.Seq.Properties.head s == any_result ==>
;         (forall (any_result: Prims.bool).
;             FStar.Seq.Properties.head s = x == any_result ==>
;             (forall (k:
;                 Prims.pure_post (frags:
;                     (FStar.Seq.Base.seq a & FStar.Seq.Base.seq a)
;                       { FStar.Seq.Base.equal s
;                           (FStar.Seq.Base.append (FStar.Pervasives.Native.fst frags)
;                               (FStar.Seq.Base.cons x (FStar.Pervasives.Native.snd frags))) })).
;                 (forall (x:
;                     frags:
;                     (FStar.Seq.Base.seq a & FStar.Seq.Base.seq a)
;                       { FStar.Seq.Base.equal s
;                           (FStar.Seq.Base.append (FStar.Pervasives.Native.fst frags)
;                               (FStar.Seq.Base.cons x (FStar.Pervasives.Native.snd frags))) }).
;                     {:pattern Prims.guard_free (k x)}
;                     k x) ==>
;                 (FStar.Seq.Properties.head s = x == true ==>
;                   (FStar.Seq.Properties.count x s > 0 ==> FStar.Seq.Base.length s > 0) /\
;                   (forall (any_result: s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0})
;                     .
;                       s == any_result ==>
;                       (forall (any_result: FStar.Seq.Base.seq a).
;                           FStar.Seq.Properties.tail s == any_result ==>
;                           (forall (any_result: FStar.Seq.Base.seq a & FStar.Seq.Base.seq a).
;                               (seq![], FStar.Seq.Properties.tail s) == any_result ==>
;                               FStar.Seq.Base.equal s
;                                 (FStar.Seq.Base.append (FStar.Pervasives.Native.fst (seq![],
;                                         FStar.Seq.Properties.tail s))
;                                     (FStar.Seq.Base.cons x
;                                         (FStar.Pervasives.Native.snd (seq![],
;                                             FStar.Seq.Properties.tail s)))))))) /\
;                 (~(FStar.Seq.Properties.head s = x = true) ==>
;                   (forall (b: Prims.bool).
;                       FStar.Seq.Properties.head s = x == b ==>
;                       (forall (frags: FStar.Seq.Base.seq a & FStar.Seq.Base.seq a)
;                           (b: FStar.Seq.Base.seq a).
;                           FStar.Seq.Base.append (FStar.Pervasives.Native.fst frags)
;                             (FStar.Pervasives.Native.snd frags) ==
;                           b ==>
;                           (forall (b: Prims.nat).
;                               FStar.Seq.Base.length (FStar.Pervasives.Native.fst frags) == b ==>
;                               FStar.Seq.Properties.count x s > 0 ==> FStar.Seq.Base.length s > 0)) /\
;                       (FStar.Seq.Properties.count x s > 0 ==> FStar.Seq.Base.length s > 0) /\
;                       (forall (any_result:
;                           s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0}).
;                           s == any_result ==>
;                           (forall (any_result: FStar.Seq.Base.seq a).
;                               FStar.Seq.Properties.tail s == any_result ==>
;                               FStar.Seq.Properties.count x (FStar.Seq.Properties.tail s) > 0 /\
;                               FStar.Seq.Base.length (FStar.Seq.Properties.tail s) <<
;                               FStar.Seq.Base.length s /\
;                               (forall (return_val:
;                                   s:
;                                   (s: FStar.Seq.Base.seq a {FStar.Seq.Properties.count x s > 0})
;                                     {FStar.Seq.Base.length s << FStar.Seq.Base.length s}).
;                                   return_val == FStar.Seq.Properties.tail s ==>
;                                   FStar.Seq.Properties.tail s == return_val ==>
;                                   (forall (any_result:
;                                       frags:
;                                       (FStar.Seq.Base.seq a & FStar.Seq.Base.seq a)
;                                         { FStar.Seq.Base.equal (FStar.Seq.Properties.tail s)
;                                             (FStar.Seq.Base.append (FStar.Pervasives.Native.fst frags
;                                                   )
;                                                 (FStar.Seq.Base.cons x
;                                                     (FStar.Pervasives.Native.snd frags))) }).
;                                       FStar.Seq.Permutation.find x (FStar.Seq.Properties.tail s) ==
;                                       any_result ==>
;                                       (forall (return_val:
;                                           frags:
;                                           (FStar.Seq.Base.seq a & FStar.Seq.Base.seq a)
;                                             { FStar.Seq.Base.equal (FStar.Seq.Properties.tail s)
;                                                 (FStar.Seq.Base.append (FStar.Pervasives.Native.fst frags
;                                                       )
;                                                     (FStar.Seq.Base.cons x
;                                                         (FStar.Pervasives.Native.snd frags))) }).
;                                           return_val ==
;                                           FStar.Seq.Permutation.find x (FStar.Seq.Properties.tail s) ==>
;                                           FStar.Seq.Permutation.find x (FStar.Seq.Properties.tail s) ==
;                                           return_val ==>
;                                           (forall (b: FStar.Seq.Base.seq a)
;                                               (b: FStar.Seq.Base.seq a).
;                                               return_val == (b, b) ==>
;                                               (FStar.Seq.Properties.count x s > 0 ==>
;                                                 FStar.Seq.Base.length s > 0) /\
;                                               (forall (any_result:
;                                                   s:
;                                                   FStar.Seq.Base.seq a
;                                                     {FStar.Seq.Properties.count x s > 0}).
;                                                   s == any_result ==>
;                                                   (forall (any_result: FStar.Seq.Base.seq a).
;                                                       FStar.Seq.Properties.tail s == any_result ==>
;                                                       (forall (any_result: Prims.prop).
;                                                           FStar.Seq.Base.equal (FStar.Seq.Properties.tail
;                                                                 s)
;                                                             (FStar.Seq.Base.append b
;                                                                 (FStar.Seq.Base.cons x b)) ==
;                                                           any_result ==>
;                                                           FStar.Seq.Base.equal (FStar.Seq.Properties.tail
;                                                                 s)
;                                                             (FStar.Seq.Base.append b
;                                                                 (FStar.Seq.Base.cons x b)) /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.Seq.Base.equal (FStar.Seq.Properties.tail
;                                                                     s)
;                                                                 (FStar.Seq.Base.append b
;                                                                     (FStar.Seq.Base.cons x b)) ==>
;                                                               (FStar.Seq.Properties.count x s > 0 ==>
;                                                                 FStar.Seq.Base.length s > 0) /\
;                                                               (forall (any_result:
;                                                                   s:
;                                                                   FStar.Seq.Base.seq a
;                                                                     { FStar.Seq.Properties.count x s >
;                                                                       0 }).
;                                                                   s == any_result ==>
;                                                                   (forall (any_result: a).
;                                                                       FStar.Seq.Properties.head s ==
;                                                                       any_result ==>
;                                                                       (FStar.Seq.Properties.count x
;                                                                           s >
;                                                                         0 ==>
;                                                                         FStar.Seq.Base.length s > 0) /\
;                                                                       (forall (any_result:
;                                                                           s:
;                                                                           FStar.Seq.Base.seq a
;                                                                             { FStar.Seq.Properties.count
;                                                                                 x
;                                                                                 s >
;                                                                               0 }).
;                                                                           s == any_result ==>
;                                                                           (forall (any_result:
;                                                                               FStar.Seq.Base.seq a).
;                                                                               FStar.Seq.Properties.tail
;                                                                                 s ==
;                                                                               any_result ==>
;                                                                               (forall (any_result:
;                                                                                   FStar.Seq.Base.seq
;                                                                                     a).
;                                                                                   FStar.Seq.Base.cons
;                                                                                     (FStar.Seq.Properties.head
;                                                                                         s)
;                                                                                     (FStar.Seq.Properties.tail
;                                                                                         s) ==
;                                                                                   any_result ==>
;                                                                                   (forall (any_result:
;                                                                                       Prims.prop).
;                                                                                       FStar.Seq.Base.equal
;                                                                                         s
;                                                                                         (FStar.Seq.Base.cons
;                                                                                             (FStar.Seq.Properties.head
;                                                                                                 s)
;                                                                                             (FStar.Seq.Properties.tail
;                                                                                                 s)) ==
;                                                                                       any_result ==>
;                                                                                       FStar.Seq.Base.equal
;                                                                                         s
;                                                                                         (FStar.Seq.Base.cons
;                                                                                             (FStar.Seq.Properties.head
;                                                                                                 s)
;                                                                                             (FStar.Seq.Properties.tail
;                                                                                                 s)) /\
;                                                                                       (forall (pure_result:
;                                                                                           Prims.unit)
;                                                                                         .
;                                                                                           FStar.Seq.Base.equal
;                                                                                             s
;                                                                                             (FStar.Seq.Base.cons
;                                                                                                 (FStar.Seq.Properties.head
;                                                                                                     s
;                                                                                                   )
;                                                                                                 (FStar.Seq.Properties.tail
;                                                                                                     s
;                                                                                                   )) ==>
;                                                                                           (FStar.Seq.Properties.count
;                                                                                               x
;                                                                                               s >
;                                                                                             0 ==>
;                                                                                             FStar.Seq.Base.length
;                                                                                               s >
;                                                                                             0) /\
;                                                                                           (forall (any_result:
;                                                                                               s:
;                                                                                               FStar.Seq.Base.seq
;                                                                                                 a
;                                                                                                 { FStar.Seq.Properties.count
;                                                                                                     x
;                                                                                                     s
;                                                                                                    >
;                                                                                                   0
;                                                                                                 }).
;                                                                                               s ==
;                                                                                               any_result ==>
;                                                                                               (forall
;                                                                                                   (any_result:
;                                                                                                   a)
;                                                                                                 .
;                                                                                                   FStar.Seq.Properties.head
;                                                                                                     s
;                                                                                                    ==
;                                                                                                   any_result ==>
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       FStar.Seq.Base.seq
;                                                                                                         a
;                                                                                                       )
;                                                                                                     .
;                                                                                                       FStar.Seq.Base.cons
;                                                                                                         (
;                                                                                                           FStar.Seq.Properties.head
;                                                                                                             s
; 
;                                                                                                         )
;                                                                                                         b
;                                                                                                        ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (any_result:
;                                                                                                           FStar.Seq.Base.seq
;                                                                                                             a
;                                                                                                            &
;                                                                                                           FStar.Seq.Base.seq
;                                                                                                             a
;                                                                                                           )
;                                                                                                         .
;                                                                                                           (FStar.Seq.Base.cons
;                                                                                                             (
;                                                                                                               FStar.Seq.Properties.head
;                                                                                                                 s
; 
;                                                                                                             )
;                                                                                                             b
;                                                                                                           ,
;                                                                                                           b) ==
;                                                                                                           any_result ==>
;                                                                                                           FStar.Seq.Base.equal
;                                                                                                             s
;                                                                                                             (
;                                                                                                               FStar.Seq.Base.append
;                                                                                                                 (
;                                                                                                                   FStar.Pervasives.Native.fst
;                                                                                                                     (FStar.Seq.Base.cons
;                                                                                                                       (
;                                                                                                                         FStar.Seq.Properties.head
;                                                                                                                           s
; 
;                                                                                                                       )
;                                                                                                                       b
;                                                                                                                     ,
;                                                                                                                     b)
; 
;                                                                                                                 )
;                                                                                                                 (
;                                                                                                                   FStar.Seq.Base.cons
;                                                                                                                     x
;                                                                                                                     (
;                                                                                                                       FStar.Pervasives.Native.snd
;                                                                                                                         (FStar.Seq.Base.cons
;                                                                                                                           (
;                                                                                                                             FStar.Seq.Properties.head
;                                                                                                                               s
; 
;                                                                                                                           )
;                                                                                                                           b
;                                                                                                                         ,
;                                                                                                                         b)
; 
;                                                                                                                     )
; 
;                                                                                                                 )
; 
;                                                                                                             )
; 
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   ))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec find’
(push) ;; push{0
; <fuel='2' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
   (and
    (implies
     ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(65,16-65,17)
     (>
      (BoxInt_proj_0
       (FStar.Seq.Properties.count
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_157b99e815dc43d99415725267e9c452_1
        x_b738e480bc5cbda7510da17d75dc9479_2))
      (BoxInt_proj_0 (BoxInt 0)))
     ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(65,16-65,17)
     (or
      label_1
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(65,16-65,17)
      (>
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b738e480bc5cbda7510da17d75dc9479_2))
       (BoxInt_proj_0 (BoxInt 0)))))
    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
        ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
        (= x_b738e480bc5cbda7510da17d75dc9479_2 @x0))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(65,4-74,5)
           (=
            (FStar.Seq.Properties.head
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b738e480bc5cbda7510da17d75dc9479_2)
            @x1))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.bool)
              ;; def=FStar.Seq.Permutation.fst(65,7-65,21); use=FStar.Seq.Permutation.fst(65,7-65,21)
              (=
               (Prims.op_Equality
                x_9cd1733a5204f989dbb2f01d5984df93_0
                (FStar.Seq.Properties.head
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b738e480bc5cbda7510da17d75dc9479_2)
                x_157b99e815dc43d99415725267e9c452_1)
               @x2))
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Tm_refine_57c2ade44d5a89ded9a0587ad5d3f4e8))
                 ;; def=Prims.fst(368,29-368,90); use=FStar.Seq.Permutation.fst(65,4-74,5)
                 (forall ((@x4 Term))
                  (! ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                    (ApplyTT @x3 @x4))
                   :pattern ((ApplyTT @x3 @x4))
                   :qid @query.4)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(65,4-74,5)
                (and
                 (implies
                  ;; def=FStar.Seq.Permutation.fst(65,7-65,21); use=FStar.Seq.Permutation.fst(65,7-65,21)
                  (=
                   (Prims.op_Equality
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    (FStar.Seq.Properties.head
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b738e480bc5cbda7510da17d75dc9479_2)
                    x_157b99e815dc43d99415725267e9c452_1)
                   (BoxBool true))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                  (and
                   (implies
                    ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(66,29-66,30)
                    (>
                     (BoxInt_proj_0
                      (FStar.Seq.Properties.count
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_157b99e815dc43d99415725267e9c452_1
                       x_b738e480bc5cbda7510da17d75dc9479_2))
                     (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(66,29-66,30)
                    (or
                     label_2
                     ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(66,29-66,30)
                     (>
                      (BoxInt_proj_0
                       (FStar.Seq.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b738e480bc5cbda7510da17d75dc9479_2))
                      (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                       ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                       (= x_b738e480bc5cbda7510da17d75dc9479_2 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                          ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Seq.Permutation.fst(65,4-74,5)
                          (=
                           (FStar.Seq.Properties.tail
                            U_zero
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_b738e480bc5cbda7510da17d75dc9479_2)
                           @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Pervasives.Native.tuple2
                               U_zero
                               U_zero
                               (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
                             ;; def=FStar.Seq.Permutation.fst(60,8-66,18); use=FStar.Seq.Permutation.fst(65,4-74,5)
                             (=
                              (FStar.Pervasives.Native.Mktuple2
                               U_zero
                               U_zero
                               (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.Seq.Base.empty U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.Seq.Properties.tail
                                U_zero
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_b738e480bc5cbda7510da17d75dc9479_2))
                              @x6))
                            ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(66,9-66,18)
                            (or
                             label_3
                             ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(66,9-66,18)
                             (Valid
                              ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(66,9-66,18)
                              (FStar.Seq.Base.equal
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_b738e480bc5cbda7510da17d75dc9479_2
                               (FStar.Seq.Base.append
                                U_zero
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                (FStar.Pervasives.Native.fst
                                 U_zero
                                 U_zero
                                 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 (FStar.Pervasives.Native.Mktuple2
                                  U_zero
                                  U_zero
                                  (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Seq.Base.empty U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Seq.Properties.tail
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b738e480bc5cbda7510da17d75dc9479_2)))
                                (FStar.Seq.Base.cons
                                 U_zero
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_157b99e815dc43d99415725267e9c452_1
                                 (FStar.Pervasives.Native.snd
                                  U_zero
                                  U_zero
                                  (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Pervasives.Native.Mktuple2
                                   U_zero
                                   U_zero
                                   (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   (FStar.Seq.Base.empty U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   (FStar.Seq.Properties.tail
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b738e480bc5cbda7510da17d75dc9479_2)))))))))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5))))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                  (not
                   ;; def=FStar.Seq.Permutation.fst(65,7-65,21); use=FStar.Seq.Permutation.fst(65,7-65,21)
                   (=
                    (Prims.op_Equality
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (FStar.Seq.Properties.head
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_b738e480bc5cbda7510da17d75dc9479_2)
                     x_157b99e815dc43d99415725267e9c452_1)
                    (BoxBool true)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(65,4-74,5)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.bool)
                      ;; def=FStar.Seq.Permutation.fst(65,7-74,5); use=FStar.Seq.Permutation.fst(65,7-74,5)
                      (=
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (FStar.Seq.Properties.head
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_b738e480bc5cbda7510da17d75dc9479_2)
                        x_157b99e815dc43d99415725267e9c452_1)
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                     (and
                      ;; def=FStar.Seq.Permutation.fst(67,9-74,5); use=FStar.Seq.Permutation.fst(67,9-74,5)
                      (forall ((@x5 Term) (@x6 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.Pervasives.Native.tuple2
                            U_zero
                            U_zero
                            (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                            (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
                          (HasType
                           @x6
                           (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                          ;; def=FStar.Seq.Permutation.fst(61,10-61,49); use=FStar.Seq.Permutation.fst(68,21-68,25)
                          (=
                           (FStar.Seq.Base.append
                            U_zero
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            (FStar.Pervasives.Native.fst
                             U_zero
                             U_zero
                             (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             @x5)
                            (FStar.Pervasives.Native.snd
                             U_zero
                             U_zero
                             (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             @x5))
                           @x6))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(68,21-68,25)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Prims.nat)
                             ;; def=FStar.Seq.Permutation.fst(62,10-62,36); use=FStar.Seq.Permutation.fst(68,21-68,25)
                             (=
                              (FStar.Seq.Base.length
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               (FStar.Pervasives.Native.fst
                                U_zero
                                U_zero
                                (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                @x5))
                              @x7)
                             ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(68,21-68,25)
                             (>
                              (BoxInt_proj_0
                               (FStar.Seq.Properties.count
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_157b99e815dc43d99415725267e9c452_1
                                x_b738e480bc5cbda7510da17d75dc9479_2))
                              (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(68,38-68,39)
                            (or
                             label_4
                             ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(68,21-68,25)
                             (>
                              (BoxInt_proj_0
                               (FStar.Seq.Base.length
                                U_zero
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_b738e480bc5cbda7510da17d75dc9479_2))
                              (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.10)))
                        :qid @query.9))
                      (implies
                       ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(68,38-68,39)
                       (>
                        (BoxInt_proj_0
                         (FStar.Seq.Properties.count
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_157b99e815dc43d99415725267e9c452_1
                          x_b738e480bc5cbda7510da17d75dc9479_2))
                        (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(68,38-68,39)
                       (or
                        label_5
                        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(68,38-68,39)
                        (>
                         (BoxInt_proj_0
                          (FStar.Seq.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_b738e480bc5cbda7510da17d75dc9479_2))
                         (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                          ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                          (= x_b738e480bc5cbda7510da17d75dc9479_2 @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                             ;; def=FStar.Seq.Permutation.fst(59,32-74,5); use=FStar.Seq.Permutation.fst(65,4-74,5)
                             (=
                              (FStar.Seq.Properties.tail
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_b738e480bc5cbda7510da17d75dc9479_2)
                              @x6))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                            (and
                             ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(68,28-68,40)
                             (or
                              label_6
                              ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(68,28-68,40)
                              (>
                               (BoxInt_proj_0
                                (FStar.Seq.Properties.count
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_157b99e815dc43d99415725267e9c452_1
                                 (FStar.Seq.Properties.tail
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b738e480bc5cbda7510da17d75dc9479_2)))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,28-68,40)
                             (or
                              label_7
                              ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,28-68,40)
                              (Valid
                               ;; def=FStar.Seq.Permutation.fst(65,4-74,5); use=FStar.Seq.Permutation.fst(68,28-68,40)
                               (Prims.precedes
                                U_zero
                                U_zero
                                Prims.nat
                                Prims.nat
                                (FStar.Seq.Base.length
                                 U_zero
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 (FStar.Seq.Properties.tail
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b738e480bc5cbda7510da17d75dc9479_2))
                                (FStar.Seq.Base.length
                                 U_zero
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_b738e480bc5cbda7510da17d75dc9479_2))))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(65,4-74,5)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Tm_refine_6e39df58af5e41565b1dda1156be22f6)
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                 (=
                                  @x7
                                  (FStar.Seq.Properties.tail
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b738e480bc5cbda7510da17d75dc9479_2))
                                 ;; def=FStar.Seq.Permutation.fst(59,32-68,40); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                 (=
                                  (FStar.Seq.Properties.tail
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b738e480bc5cbda7510da17d75dc9479_2)
                                  @x7))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Tm_refine_e55febafd4c728072aadd1a703c3035b)
                                    ;; def=FStar.Seq.Permutation.fst(60,8-68,40); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                    (=
                                     (FStar.Seq.Permutation.find
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_157b99e815dc43d99415725267e9c452_1
                                      (FStar.Seq.Properties.tail
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_b738e480bc5cbda7510da17d75dc9479_2))
                                     @x8))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Tm_refine_e55febafd4c728072aadd1a703c3035b)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                       (=
                                        @x9
                                        (FStar.Seq.Permutation.find
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_157b99e815dc43d99415725267e9c452_1
                                         (FStar.Seq.Properties.tail
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          x_b738e480bc5cbda7510da17d75dc9479_2)))
                                       ;; def=FStar.Seq.Permutation.fst(68,10-68,40); use=FStar.Seq.Permutation.fst(68,10-68,40)
                                       (=
                                        (FStar.Seq.Permutation.find
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_157b99e815dc43d99415725267e9c452_1
                                         (FStar.Seq.Properties.tail
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          x_b738e480bc5cbda7510da17d75dc9479_2))
                                        @x9))
                                      ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (HasType
                                          @x10
                                          (FStar.Seq.Base.seq
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0))
                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x11
                                              (FStar.Seq.Base.seq
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0))
                                             ;; def=FStar.Seq.Permutation.fst(68,10-68,18); use=FStar.Seq.Permutation.fst(68,10-68,18)
                                             (=
                                              @x9
                                              (FStar.Pervasives.Native.Mktuple2
                                               U_zero
                                               U_zero
                                               (FStar.Seq.Base.seq
                                                U_zero
                                                x_9cd1733a5204f989dbb2f01d5984df93_0)
                                               (FStar.Seq.Base.seq
                                                U_zero
                                                x_9cd1733a5204f989dbb2f01d5984df93_0)
                                               @x10
                                               @x11)))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                            (and
                                             (implies
                                              ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(69,34-69,35)
                                              (>
                                               (BoxInt_proj_0
                                                (FStar.Seq.Properties.count
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 x_157b99e815dc43d99415725267e9c452_1
                                                 x_b738e480bc5cbda7510da17d75dc9479_2))
                                               (BoxInt_proj_0 (BoxInt 0)))
                                              ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(69,34-69,35)
                                              (or
                                               label_8
                                               ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(69,34-69,35)
                                               (>
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_b738e480bc5cbda7510da17d75dc9479_2))
                                                (BoxInt_proj_0 (BoxInt 0)))))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x12
                                                  Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                                                 ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                 (= x_b738e480bc5cbda7510da17d75dc9479_2 @x12))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x13
                                                     (FStar.Seq.Base.seq
                                                      U_zero
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                    ;; def=FStar.Seq.Base.fsti(166,21-166,23); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                    (=
                                                     (FStar.Seq.Properties.tail
                                                      U_zero
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                      x_b738e480bc5cbda7510da17d75dc9479_2)
                                                     @x13))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                   (forall ((@x14 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x14 Prims.prop)
                                                       ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                       (=
                                                        (FStar.Seq.Base.equal
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                         (FStar.Seq.Properties.tail
                                                          U_zero
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          x_b738e480bc5cbda7510da17d75dc9479_2)
                                                         (FStar.Seq.Base.append
                                                          U_zero
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          @x10
                                                          (FStar.Seq.Base.cons
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           x_157b99e815dc43d99415725267e9c452_1
                                                           @x11)))
                                                        @x14))
                                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                      (and
                                                       ;; def=FStar.Seq.Permutation.fst(69,13-70,58); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                       (or
                                                        label_9
                                                        ;; def=FStar.Seq.Permutation.fst(69,13-70,58); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                        (Valid
                                                         ;; def=FStar.Seq.Permutation.fst(69,13-70,58); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                         (FStar.Seq.Base.equal
                                                          U_zero
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          (FStar.Seq.Properties.tail
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           x_b738e480bc5cbda7510da17d75dc9479_2)
                                                          (FStar.Seq.Base.append
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           @x10
                                                           (FStar.Seq.Base.cons
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_157b99e815dc43d99415725267e9c452_1
                                                            @x11)))))
                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.unit)
                                                           ;; def=FStar.Seq.Permutation.fst(69,13-70,58); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                           (Valid
                                                            ;; def=FStar.Seq.Permutation.fst(69,13-70,58); use=FStar.Seq.Permutation.fst(69,6-69,12)
                                                            (FStar.Seq.Base.equal
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             (FStar.Seq.Properties.tail
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              x_b738e480bc5cbda7510da17d75dc9479_2)
                                                             (FStar.Seq.Base.append
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              @x10
                                                              (FStar.Seq.Base.cons
                                                               U_zero
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               x_157b99e815dc43d99415725267e9c452_1
                                                               @x11)))))
                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                          (and
                                                           (implies
                                                            ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(72,44-72,45)
                                                            (>
                                                             (BoxInt_proj_0
                                                              (FStar.Seq.Properties.count
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               x_157b99e815dc43d99415725267e9c452_1
                                                               x_b738e480bc5cbda7510da17d75dc9479_2))
                                                             (BoxInt_proj_0 (BoxInt 0)))
                                                            ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(72,44-72,45)
                                                            (or
                                                             label_10
                                                             ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(72,44-72,45)
                                                             (>
                                                              (BoxInt_proj_0
                                                               (FStar.Seq.Base.length
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                x_b738e480bc5cbda7510da17d75dc9479_2))
                                                              (BoxInt_proj_0 (BoxInt 0)))))
                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                           (forall ((@x16 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x16
                                                                Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                                                               ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                               (=
                                                                x_b738e480bc5cbda7510da17d75dc9479_2
                                                                @x16))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                              (forall ((@x17 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x17
                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                  ;; def=FStar.Seq.Base.fsti(60,20-60,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                  (=
                                                                   (FStar.Seq.Properties.head
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                   @x17))
                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                 (and
                                                                  (implies
                                                                   ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(72,57-72,58)
                                                                   (>
                                                                    (BoxInt_proj_0
                                                                     (FStar.Seq.Properties.count
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      x_157b99e815dc43d99415725267e9c452_1
                                                                      x_b738e480bc5cbda7510da17d75dc9479_2))
                                                                    (BoxInt_proj_0 (BoxInt 0)))
                                                                   ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(72,57-72,58)
                                                                   (or
                                                                    label_11
                                                                    ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(72,57-72,58)
                                                                    (>
                                                                     (BoxInt_proj_0
                                                                      (FStar.Seq.Base.length
                                                                       U_zero
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                       x_b738e480bc5cbda7510da17d75dc9479_2))
                                                                     (BoxInt_proj_0 (BoxInt 0)))))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                  (forall ((@x18 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x18
                                                                       Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                                                                      ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                      (=
                                                                       x_b738e480bc5cbda7510da17d75dc9479_2
                                                                       @x18))
                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                     (forall ((@x19 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x19
                                                                          (FStar.Seq.Base.seq
                                                                           U_zero
                                                                           x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                         ;; def=FStar.Seq.Base.fsti(60,26-60,27); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                         (=
                                                                          (FStar.Seq.Properties.tail
                                                                           U_zero
                                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                           x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                          @x19))
                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                        (forall ((@x20 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x20
                                                                             (FStar.Seq.Base.seq
                                                                              U_zero
                                                                              x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                            ;; def=FStar.Seq.Base.fsti(166,32-166,34); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                            (=
                                                                             (FStar.Seq.Base.cons
                                                                              U_zero
                                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                              (FStar.Seq.Properties.head
                                                                               U_zero
                                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                               x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                              (FStar.Seq.Properties.tail
                                                                               U_zero
                                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                               x_b738e480bc5cbda7510da17d75dc9479_2))
                                                                             @x20))
                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                           (forall ((@x21 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x21
                                                                                Prims.prop)
                                                                               ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                               (=
                                                                                (FStar.Seq.Base.equal
                                                                                 U_zero
                                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                 x_b738e480bc5cbda7510da17d75dc9479_2
                                                                                 (FStar.Seq.Base.cons
                                                                                  U_zero
                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                  (FStar.Seq.Properties.head
                                                                                   U_zero
                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                   x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                  (FStar.Seq.Properties.tail
                                                                                   U_zero
                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                   x_b738e480bc5cbda7510da17d75dc9479_2)))
                                                                                @x21))
                                                                              ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                              (and
                                                                               ;; def=FStar.Seq.Permutation.fst(71,13-72,61); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                               (or
                                                                                label_12
                                                                                ;; def=FStar.Seq.Permutation.fst(71,13-72,61); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                                (Valid
                                                                                 ;; def=FStar.Seq.Permutation.fst(71,13-72,61); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                                 (FStar.Seq.Base.equal
                                                                                  U_zero
                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                  x_b738e480bc5cbda7510da17d75dc9479_2
                                                                                  (FStar.Seq.Base.cons
                                                                                   U_zero
                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                   (FStar.Seq.Properties.head
                                                                                    U_zero
                                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                    x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                   (FStar.Seq.Properties.tail
                                                                                    U_zero
                                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                    x_b738e480bc5cbda7510da17d75dc9479_2)))))
                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                               (forall ((@x22 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x22
                                                                                    Prims.unit)
                                                                                   ;; def=FStar.Seq.Permutation.fst(71,13-72,61); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                                   (Valid
                                                                                    ;; def=FStar.Seq.Permutation.fst(71,13-72,61); use=FStar.Seq.Permutation.fst(71,6-71,12)
                                                                                    (FStar.Seq.Base.equal
                                                                                     U_zero
                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                     x_b738e480bc5cbda7510da17d75dc9479_2
                                                                                     (FStar.Seq.Base.cons
                                                                                      U_zero
                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                      (FStar.Seq.Properties.head
                                                                                       U_zero
                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                       x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                      (FStar.Seq.Properties.tail
                                                                                       U_zero
                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                       x_b738e480bc5cbda7510da17d75dc9479_2)))))
                                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                  (and
                                                                                   (implies
                                                                                    ;; def=FStar.Seq.Permutation.fst(59,41-59,54); use=FStar.Seq.Permutation.fst(73,25-73,26)
                                                                                    (>
                                                                                     (BoxInt_proj_0
                                                                                      (FStar.Seq.Properties.count
                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                       x_157b99e815dc43d99415725267e9c452_1
                                                                                       x_b738e480bc5cbda7510da17d75dc9479_2))
                                                                                     (BoxInt_proj_0
                                                                                      (BoxInt 0)))
                                                                                    ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(73,25-73,26)
                                                                                    (or
                                                                                     label_13
                                                                                     ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(73,25-73,26)
                                                                                     (>
                                                                                      (BoxInt_proj_0
                                                                                       (FStar.Seq.Base.length
                                                                                        U_zero
                                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                        x_b738e480bc5cbda7510da17d75dc9479_2))
                                                                                      (BoxInt_proj_0
                                                                                       (BoxInt 0)))))
                                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                   (forall
                                                                                     ((@x23 Term))
                                                                                    (! (implies
                                                                                      (and
                                                                                       (HasType
                                                                                        @x23
                                                                                        Tm_refine_3dcfcba4c9420a4566542df2c41e5b4e)
                                                                                       ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                       (=
                                                                                        x_b738e480bc5cbda7510da17d75dc9479_2
                                                                                        @x23))
                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                      (forall
                                                                                        ((@x24 Term))
                                                                                       (! (implies
                                                                                         (and
                                                                                          (HasType
                                                                                           @x24
                                                                                           x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                          ;; def=FStar.Seq.Base.fsti(60,20-60,21); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                          (=
                                                                                           (FStar.Seq.Properties.head
                                                                                            U_zero
                                                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                            x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                           @x24))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                         (forall
                                                                                           ((@x25
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x25
                                                                                              (FStar.Seq.Base.seq
                                                                                               U_zero
                                                                                               x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                                             ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                             (=
                                                                                              (FStar.Seq.Base.cons
                                                                                               U_zero
                                                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                               (FStar.Seq.Properties.head
                                                                                                U_zero
                                                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                               @x10)
                                                                                              @x25))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                            (forall
                                                                                              ((@x26
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x26
                                                                                                 (FStar.Pervasives.Native.tuple2
                                                                                                  U_zero
                                                                                                  U_zero
                                                                                                  (FStar.Seq.Base.seq
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                  (FStar.Seq.Base.seq
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)))
                                                                                                ;; def=FStar.Seq.Permutation.fst(60,8-73,31); use=FStar.Seq.Permutation.fst(65,4-74,5)
                                                                                                (=
                                                                                                 (FStar.Pervasives.Native.Mktuple2
                                                                                                  U_zero
                                                                                                  U_zero
                                                                                                  (FStar.Seq.Base.seq
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                  (FStar.Seq.Base.seq
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                  (FStar.Seq.Base.cons
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                   (FStar.Seq.Properties.head
                                                                                                    U_zero
                                                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                    x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                                   @x10)
                                                                                                  @x11)
                                                                                                 @x26))
                                                                                               ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(73,6-73,31)
                                                                                               (or
                                                                                                label_14
                                                                                                ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(73,6-73,31)
                                                                                                (Valid
                                                                                                 ;; def=FStar.Seq.Permutation.fst(63,6-63,67); use=FStar.Seq.Permutation.fst(73,6-73,31)
                                                                                                 (FStar.Seq.Base.equal
                                                                                                  U_zero
                                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                  x_b738e480bc5cbda7510da17d75dc9479_2
                                                                                                  (FStar.Seq.Base.append
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                   (FStar.Pervasives.Native.fst
                                                                                                    U_zero
                                                                                                    U_zero
                                                                                                    (FStar.Seq.Base.seq
                                                                                                     U_zero
                                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                    (FStar.Seq.Base.seq
                                                                                                     U_zero
                                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                    (FStar.Pervasives.Native.Mktuple2
                                                                                                     U_zero
                                                                                                     U_zero
                                                                                                     (FStar.Seq.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Seq.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Seq.Base.cons
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                      (FStar.Seq.Properties.head
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                       x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                                      @x10)
                                                                                                     @x11))
                                                                                                   (FStar.Seq.Base.cons
                                                                                                    U_zero
                                                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                    x_157b99e815dc43d99415725267e9c452_1
                                                                                                    (FStar.Pervasives.Native.snd
                                                                                                     U_zero
                                                                                                     U_zero
                                                                                                     (FStar.Seq.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Seq.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Pervasives.Native.Mktuple2
                                                                                                      U_zero
                                                                                                      U_zero
                                                                                                      (FStar.Seq.Base.seq
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                      (FStar.Seq.Base.seq
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                      (FStar.Seq.Base.cons
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                       (FStar.Seq.Properties.head
                                                                                                        U_zero
                                                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                        x_b738e480bc5cbda7510da17d75dc9479_2)
                                                                                                       @x10)
                                                                                                      @x11))))))))
                                                                                              :qid
                                                                                               @query.32)))
                                                                                           :qid
                                                                                            @query.31)))
                                                                                        :qid
                                                                                         @query.30)))
                                                                                     :qid @query.29))))
                                                                                 :qid @query.28))))
                                                                             :qid @query.27)))
                                                                          :qid @query.26)))
                                                                       :qid @query.25)))
                                                                    :qid @query.24))))
                                                                :qid @query.23)))
                                                             :qid @query.22))))
                                                         :qid @query.21))))
                                                     :qid @query.20)))
                                                  :qid @query.19)))
                                               :qid @query.18))))
                                           :qid @query.17)))
                                        :qid @query.16)))
                                     :qid @query.15)))
                                  :qid @query.14)))
                               :qid @query.13))))
                           :qid @query.12)))
                        :qid @query.11))))
                    :qid @query.8)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))))
  :named @query))
(set-option :rlimit 5000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (FStar.Seq.Permutation.find, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___209 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ccfa80c9372aa860984c071343ac4c56 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named refinement_kinding_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named refinement_interpretation_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
; haseq for Tm_refine_ccfa80c9372aa860984c071343ac4c56
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named haseqTm_refine_ccfa80c9372aa860984c071343ac4c56))
(declare-fun Tm_refine_918349583931e4154755185cfad488b4 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_918349583931e4154755185cfad488b4))
  :named refinement_kinding_Tm_refine_918349583931e4154755185cfad488b4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_918349583931e4154755185cfad488b4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u2 @x3 @x4)))
          (HasType @x7 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u2 @x3 @x4)))
          ;; def=FStar.Seq.Permutation.fst(80,52-80,58); use=FStar.Seq.Permutation.fst(80,52-80,58)
          (not (= @x6 @x7)))
         ;; def=FStar.Seq.Permutation.fst(80,63-80,73); use=FStar.Seq.Permutation.fst(80,63-80,73)
         (not (= (ApplyTT @x5 @x6) (ApplyTT @x5 @x7))))
        :qid refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_918349583931e4154755185cfad488b4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4))
  :named refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4))
; haseq for Tm_refine_918349583931e4154755185cfad488b4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_918349583931e4154755185cfad488b4))
  :named haseqTm_refine_918349583931e4154755185cfad488b4))

(declare-fun Tm_refine_7efbbdeae2147ab474153324acc9bb19 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(81,39-81,112); use=FStar.Seq.Permutation.fst(81,39-81,112)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7efbbdeae2147ab474153324acc9bb19))
  :named refinement_kinding_Tm_refine_7efbbdeae2147ab474153324acc9bb19))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(81,39-81,112); use=FStar.Seq.Permutation.fst(81,39-81,112)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(81,39-81,112); use=FStar.Seq.Permutation.fst(81,39-81,112)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
         ;; def=FStar.Seq.Permutation.fst(81,75-81,111); use=FStar.Seq.Permutation.fst(81,75-81,111)
         (=
          (FStar.Seq.Base.index @u2 @x3 @x4 @x7)
          (FStar.Seq.Base.index @u2 @x3 @x5 (ApplyTT @x6 @x7))))
        :qid refinement_interpretation_Tm_refine_7efbbdeae2147ab474153324acc9bb19.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7efbbdeae2147ab474153324acc9bb19))
  :named refinement_interpretation_Tm_refine_7efbbdeae2147ab474153324acc9bb19))
; haseq for Tm_refine_7efbbdeae2147ab474153324acc9bb19
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(81,39-81,112); use=FStar.Seq.Permutation.fst(81,39-81,112)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7efbbdeae2147ab474153324acc9bb19 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7efbbdeae2147ab474153324acc9bb19))
  :named haseqTm_refine_7efbbdeae2147ab474153324acc9bb19))

; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0)
;   (_: Prims.squash (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1))
;   (_:
;   Prims.squash (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;         (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         x <> y ==> f x <> f y))
;   (_:
;   Prims.squash (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;         FStar.Seq.Base.index s0 i == FStar.Seq.Base.index s1 (f i))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Permutation.is_permutation s0 s1 f ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.Seq.Permutation.is_permutation s0 s1 f <==>
;           FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;           (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;               (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;               x <> y ==> f x <> f y) /\
;           (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;               FStar.Seq.Base.index s0 i == FStar.Seq.Base.index s1 (f i))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let introduce_is_permutation’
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
       (HasType @x0 (Tm_type uu___209))
       (HasType @x1 (FStar.Seq.Base.seq uu___209 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___209 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___209 @x0 @x1))
       (HasType @x4 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 uu___209 @x0 @x1 @x2))
       (HasType @x5 (Tm_refine_918349583931e4154755185cfad488b4 uu___209 @x0 @x1 @x3))
       (HasType @x6 (Tm_refine_7efbbdeae2147ab474153324acc9bb19 uu___209 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(85,5-85,41)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(84,7-84,29); use=FStar.Seq.Permutation.fst(85,5-85,41)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(84,7-84,29); use=FStar.Seq.Permutation.fst(85,5-85,41)
               (Valid
                ;; def=FStar.Seq.Permutation.fst(84,7-84,29); use=FStar.Seq.Permutation.fst(85,5-85,41)
                (FStar.Seq.Permutation.is_permutation uu___209 @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(85,5-85,41)
         (forall ((@x8 Term))
          (! (implies
            (and
             (HasType @x8 Prims.unit)
             ;; def=FStar.Seq.Permutation.fst(34,10-41,52); use=FStar.Seq.Permutation.fst(85,5-85,33)
             (iff
              ;; def=FStar.Seq.Permutation.fst(34,11-34,33); use=FStar.Seq.Permutation.fst(85,5-85,33)
              (Valid
               ;; def=FStar.Seq.Permutation.fst(34,11-34,33); use=FStar.Seq.Permutation.fst(85,5-85,33)
               (FStar.Seq.Permutation.is_permutation uu___209 @x0 @x1 @x2 @x3))
              ;; def=FStar.Seq.Permutation.fst(36,11-41,51); use=FStar.Seq.Permutation.fst(85,5-85,33)
              (and
               ;; def=FStar.Seq.Permutation.fst(36,11-36,41); use=FStar.Seq.Permutation.fst(85,5-85,33)
               (= (FStar.Seq.Base.length uu___209 @x0 @x1) (FStar.Seq.Base.length uu___209 @x0 @x2))
               ;; def=FStar.Seq.Permutation.fst(38,11-38,46); use=FStar.Seq.Permutation.fst(85,5-85,33)
               (forall ((@x9 Term) (@x10 Term))
                (! (implies
                  (and
                   (HasType
                    @x9
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1)))
                   (HasType
                    @x10
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1)))
                   ;; def=FStar.Seq.Permutation.fst(38,24-38,30); use=FStar.Seq.Permutation.fst(85,5-85,33)
                   (not (= @x9 @x10)))
                  ;; def=FStar.Seq.Permutation.fst(38,35-38,45); use=FStar.Seq.Permutation.fst(85,5-85,33)
                  (not (= (ApplyTT @x3 @x9) (ApplyTT @x3 @x10))))
                 :qid @query.4))
               ;; def=FStar.Seq.Permutation.fst(40,11-41,51); use=FStar.Seq.Permutation.fst(85,5-85,33)
               (forall ((@x9 Term))
                (! (implies
                  (HasType @x9 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___209 @x0 @x1))
                  ;; def=FStar.Seq.Permutation.fst(41,14-41,50); use=FStar.Seq.Permutation.fst(85,5-85,33)
                  (=
                   (FStar.Seq.Base.index uu___209 @x0 @x1 @x9)
                   (FStar.Seq.Base.index uu___209 @x0 @x2 (ApplyTT @x3 @x9))))
                 :qid @query.5)))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (ApplyTT @x7 @x8)))
           :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.introduce_is_permutation, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___209 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ccfa80c9372aa860984c071343ac4c56 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named refinement_kinding_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named refinement_interpretation_Tm_refine_ccfa80c9372aa860984c071343ac4c56))
; haseq for Tm_refine_ccfa80c9372aa860984c071343ac4c56
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(79,39-79,71); use=FStar.Seq.Permutation.fst(79,39-79,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ccfa80c9372aa860984c071343ac4c56 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ccfa80c9372aa860984c071343ac4c56))
  :named haseqTm_refine_ccfa80c9372aa860984c071343ac4c56))
(declare-fun Tm_refine_dbdd05afc573883e1e44c3538c984710 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(85,5-85,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(85,5-85,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Seq.Permutation.fst(85,5-85,41)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (FStar.Seq.Base.length @u2 @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; haseq for Tm_refine_dbdd05afc573883e1e44c3538c984710
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(85,5-85,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2))))
    :qid haseqTm_refine_dbdd05afc573883e1e44c3538c984710))
  :named haseqTm_refine_dbdd05afc573883e1e44c3538c984710))

(declare-fun Tm_refine_918349583931e4154755185cfad488b4 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_918349583931e4154755185cfad488b4))
  :named refinement_kinding_Tm_refine_918349583931e4154755185cfad488b4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_918349583931e4154755185cfad488b4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u2 @x3 @x4)))
          (HasType @x7 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u2 @x3 @x4)))
          ;; def=FStar.Seq.Permutation.fst(80,52-80,58); use=FStar.Seq.Permutation.fst(80,52-80,58)
          (not (= @x6 @x7)))
         ;; def=FStar.Seq.Permutation.fst(80,63-80,73); use=FStar.Seq.Permutation.fst(80,63-80,73)
         (not (= (ApplyTT @x5 @x6) (ApplyTT @x5 @x7))))
        :qid refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_918349583931e4154755185cfad488b4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4))
  :named refinement_interpretation_Tm_refine_918349583931e4154755185cfad488b4))
; haseq for Tm_refine_918349583931e4154755185cfad488b4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(80,39-80,74); use=FStar.Seq.Permutation.fst(80,39-80,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_918349583931e4154755185cfad488b4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_918349583931e4154755185cfad488b4))
  :named haseqTm_refine_918349583931e4154755185cfad488b4))


; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0)
;   (_: Prims.squash (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1)).
;   (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;       (* - Could not prove post-condition *)
;       forall (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;           t:
;           Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;           Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))) /\
;         (x <> y ==>
;           FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;           t:
;           Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;           Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)))) /\
;   (forall (_:
;       Prims.squash (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;             (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;             x <> y ==> f x <> f y))
;       (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;       (i >= 0 /\ i < FStar.Seq.Base.length s0 ==>
;         FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i) /\
;       (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s0}).
;           i == any_result ==>
;           (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;               f i == any_result ==>
;               FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) (f i) ==>
;               f i >= 0 /\ f i < FStar.Seq.Base.length s1)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let introduce_is_permutation’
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
       (HasType @x0 (Tm_type uu___209))
       (HasType @x1 (FStar.Seq.Base.seq uu___209 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___209 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___209 @x0 @x1))
       (HasType @x4 (Tm_refine_ccfa80c9372aa860984c071343ac4c56 uu___209 @x0 @x1 @x2)))
      (and
       ;; def=FStar.Seq.Permutation.fst(85,5-85,41); use=FStar.Seq.Permutation.fst(85,5-85,41)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1)))
          ;; def=FStar.Seq.Permutation.fst(80,49-80,73); use=FStar.Seq.Permutation.fst(85,5-85,41)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1)))
             ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (and
              (implies
               ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(85,5-85,41)
               (=
                (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1))
                (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___209 @x0 @x1))
               ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(80,57-80,58)
               (or
                label_1
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(85,5-85,41)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(85,5-85,41)
                 (Prims.hasEq
                  U_zero
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1))))))
              (implies
               (and
                ;; def=FStar.Seq.Permutation.fst(80,52-80,58); use=FStar.Seq.Permutation.fst(85,5-85,41)
                (not (= @x5 @x6))
                ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(85,5-85,41)
                (=
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1))
                 (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___209 @x0 @x1)))
               ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(39,53-39,73)
               (or
                label_2
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(85,5-85,41)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(85,5-85,41)
                 (Prims.hasEq
                  U_zero
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1))))))))
            :qid @query.2)))
         :qid @query.1))
       (forall ((@x5 Term) (@x6 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_refine_918349583931e4154755185cfad488b4 uu___209 @x0 @x1 @x3))
           (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___209 @x0 @x1)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(85,5-85,41)
          (and
           (implies
            ;; def=FStar.Seq.Permutation.fst(81,54-81,71); use=FStar.Seq.Permutation.fst(85,5-85,41)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.Seq.Permutation.fst(81,54-81,71); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length uu___209 @x0 @x1))))
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(81,109-81,110)
            (or
             label_3
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(85,5-85,41)
             (BoxBool_proj_0
              (FStar.IntegerIntervals.interval_condition
               (BoxInt 0)
               (FStar.Seq.Base.length uu___209 @x0 @x1)
               @x6))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(85,5-85,41)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___209 @x0 @x1))
               ;; def=FStar.Seq.Permutation.fst(81,39-81,112); use=FStar.Seq.Permutation.fst(85,5-85,41)
               (= @x6 @x7))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(85,5-85,41)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType
                   @x8
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___209 @x0 @x1)))
                  ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Permutation.fst(85,5-85,41)
                  (= (ApplyTT @x3 @x6) @x8)
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(85,5-85,41)
                  (BoxBool_proj_0
                   (FStar.IntegerIntervals.interval_condition
                    (BoxInt 0)
                    (FStar.Seq.Base.length uu___209 @x0 @x1)
                    (ApplyTT @x3 @x6))))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(85,5-85,41)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(81,106-81,111)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(85,5-85,41)
                   (>= (BoxInt_proj_0 (ApplyTT @x3 @x6)) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(81,106-81,111)
                  (or
                   label_5
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(85,5-85,41)
                   (<
                    (BoxInt_proj_0 (ApplyTT @x3 @x6))
                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___209 @x0 @x2))))))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.3))))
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

; QUERY ID: (FStar.Seq.Permutation.introduce_is_permutation, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___217 () Universe)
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
 (! ;; def=FStar.Seq.Permutation.fst(88,4-95,52); use=FStar.Seq.Permutation.fst(96,5-96,34)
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
(declare-fun Tm_refine_dbdd05afc573883e1e44c3538c984710 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(96,5-96,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_kinding_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(96,5-96,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Seq.Permutation.fst(96,5-96,34)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (FStar.Seq.Base.length @u2 @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
  :named refinement_interpretation_Tm_refine_dbdd05afc573883e1e44c3538c984710))
; haseq for Tm_refine_dbdd05afc573883e1e44c3538c984710
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Seq.Permutation.fst(96,5-96,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbdd05afc573883e1e44c3538c984710 @u0 @x1 @x2))))
    :qid haseqTm_refine_dbdd05afc573883e1e44c3538c984710))
  :named haseqTm_refine_dbdd05afc573883e1e44c3538c984710))



; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (f: FStar.Seq.Permutation.index_fun s0)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 ==>
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;           (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))) /\
;           (x <> y ==>
;             FStar.IntegerIntervals.under (FStar.Seq.Base.length s0) ==
;             t:
;             Prims.int{FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) t} ==>
;             Prims.hasEq (FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))))) /\
;   (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;     (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;         (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;         {:pattern f x; f y}
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;         (i >= 0 /\ i < FStar.Seq.Base.length s0 ==>
;           FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i) /\
;         (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             i == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                 f i == any_result ==>
;                 FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) (f i) ==>
;                 f i >= 0 /\ f i < FStar.Seq.Base.length s1))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_is_permutation_pats’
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
       (HasType @x0 (Tm_type uu___217))
       (HasType @x1 (FStar.Seq.Base.seq uu___217 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___217 @x0))
       (HasType @x3 (FStar.Seq.Permutation.index_fun uu___217 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Seq.Permutation.fst(90,11-95,51); use=FStar.Seq.Permutation.fst(96,5-96,34)
      (and
       (implies
        ;; def=FStar.Seq.Permutation.fst(90,11-90,41); use=FStar.Seq.Permutation.fst(96,5-96,34)
        (= (FStar.Seq.Base.length uu___217 @x0 @x1) (FStar.Seq.Base.length uu___217 @x0 @x2))
        ;; def=FStar.Seq.Permutation.fst(90,11-92,67); use=FStar.Seq.Permutation.fst(96,5-96,34)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1)))
           ;; def=FStar.Seq.Permutation.fst(92,21-92,66); use=FStar.Seq.Permutation.fst(96,5-96,34)
           (forall ((@x6 Term))
            (! (implies
              (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1)))
              ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fst(96,5-96,34)
              (and
               (implies
                ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(96,5-96,34)
                (=
                 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1))
                 (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___217 @x0 @x1))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(92,50-92,51)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(96,5-96,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(96,5-96,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1))))))
               (implies
                (and
                 ;; def=FStar.Seq.Permutation.fst(92,45-92,51); use=FStar.Seq.Permutation.fst(96,5-96,34)
                 (not (= @x5 @x6))
                 ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Seq.Permutation.fst(96,5-96,34)
                 (=
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1))
                  (Tm_refine_dbdd05afc573883e1e44c3538c984710 uu___217 @x0 @x1)))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fsti(39,53-39,73)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(96,5-96,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Permutation.fst(96,5-96,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Seq.Permutation.fst(90,11-92,67); use=FStar.Seq.Permutation.fst(96,5-96,34)
        (and
         ;; def=FStar.Seq.Permutation.fst(90,11-90,41); use=FStar.Seq.Permutation.fst(96,5-96,34)
         (= (FStar.Seq.Base.length uu___217 @x0 @x1) (FStar.Seq.Base.length uu___217 @x0 @x2))
         ;; def=FStar.Seq.Permutation.fst(92,11-92,67); use=FStar.Seq.Permutation.fst(96,5-96,34)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1)))
             (HasType @x6 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1)))
             ;; def=FStar.Seq.Permutation.fst(92,45-92,51); use=FStar.Seq.Permutation.fst(96,5-96,34)
             (not (= @x5 @x6)))
            ;; def=FStar.Seq.Permutation.fst(92,56-92,66); use=FStar.Seq.Permutation.fst(96,5-96,34)
            (not (= (ApplyTT @x3 @x5) (ApplyTT @x3 @x6))))
           :pattern ((ApplyTT @x3 @x5) (ApplyTT @x3 @x6))
           :qid @query.3)))
        ;; def=FStar.Seq.Permutation.fst(90,11-95,51); use=FStar.Seq.Permutation.fst(96,5-96,34)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___217 @x0 @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(96,5-96,34)
           (and
            (implies
             ;; def=FStar.Seq.Permutation.fst(94,26-94,43); use=FStar.Seq.Permutation.fst(96,5-96,34)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(96,5-96,34)
              (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Seq.Permutation.fst(94,26-94,43); use=FStar.Seq.Permutation.fst(96,5-96,34)
              (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___217 @x0 @x1))))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(95,48-95,49)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(96,5-96,34)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition
                (BoxInt 0)
                (FStar.Seq.Base.length uu___217 @x0 @x1)
                @x5))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(96,5-96,34)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___217 @x0 @x1))
                ;; def=FStar.Seq.Permutation.fst(94,11-95,51); use=FStar.Seq.Permutation.fst(96,5-96,34)
                (= @x5 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(96,5-96,34)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___217 @x0 @x1)))
                   ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Permutation.fst(96,5-96,34)
                   (= (ApplyTT @x3 @x5) @x7)
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(96,5-96,34)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.Seq.Base.length uu___217 @x0 @x1)
                     (ApplyTT @x3 @x5))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(96,5-96,34)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(95,45-95,50)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(96,5-96,34)
                    (>= (BoxInt_proj_0 (ApplyTT @x3 @x5)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(95,45-95,50)
                   (or
                    label_5
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Permutation.fst(96,5-96,34)
                    (<
                     (BoxInt_proj_0 (ApplyTT @x3 @x5))
                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___217 @x0 @x2))))))
                 :qid @query.6)))
              :qid @query.5))))
          :qid @query.4)))))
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

; QUERY ID: (FStar.Seq.Permutation.reveal_is_permutation_pats, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___182 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall ('a: Type)
;   (s: FStar.Seq.Base.seq 'a {FStar.Seq.Base.length s > 0})
;   (f: FStar.Seq.Permutation.index_fun (FStar.Seq.Properties.tail s))
;   (n: Prims.nat{n < FStar.Seq.Base.length s}).
;   (* - Could not prove post-condition *)
;   forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s)).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post (FStar.IntegerIntervals.under (FStar.Seq.Base.length s))).
;       (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s)).
;           {:pattern Prims.guard_free (k x)}
;           k x) ==>
;       (i = 0 == true ==>
;         n >= 0 /\ n < FStar.Seq.Base.length s ==>
;         FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s) n) /\
;       (~(i = 0 = true) ==>
;         (forall (b: Prims.bool).
;             i = 0 == b ==>
;             FStar.IntegerIntervals.interval_condition 0
;               (FStar.Seq.Base.length (FStar.Seq.Properties.tail s))
;               (i - 1) /\
;             (forall (return_val:
;                 FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail s))).
;                 return_val == i - 1 ==>
;                 (forall (any_result:
;                     FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail s
;                           ))).
;                     f (i - 1) == any_result ==>
;                     (forall (return_val:
;                         FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                   s))).
;                         return_val == f (i - 1) ==>
;                         f (i - 1) == return_val ==>
;                         (forall (any_result: Prims.bool).
;                             f (i - 1) < n == any_result ==>
;                             (forall (k:
;                                 Prims.pure_post (FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                           s))).
;                                 (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s)).
;                                     {:pattern Prims.guard_free (k x)}
;                                     k x) ==>
;                                 (f (i - 1) < n == true ==>
;                                   FStar.IntegerIntervals.interval_condition 0
;                                     (FStar.Seq.Base.length (FStar.Seq.Properties.tail s))
;                                     (i - 1) /\
;                                   (forall (return_val:
;                                       FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                 s))).
;                                       return_val == i - 1 ==>
;                                       (forall (any_result:
;                                           FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                     s))).
;                                           f (i - 1) == any_result ==>
;                                           FStar.IntegerIntervals.interval_condition 0
;                                             (FStar.Seq.Base.length (FStar.Seq.Properties.tail s))
;                                             (f (i - 1)) ==>
;                                           FStar.IntegerIntervals.interval_condition 0
;                                             (FStar.Seq.Base.length s)
;                                             (f (i - 1))))) /\
;                                 (~(f (i - 1) < n = true) ==>
;                                   (forall (b: Prims.bool).
;                                       f (i - 1) < n == b ==>
;                                       FStar.IntegerIntervals.interval_condition 0
;                                         (FStar.Seq.Base.length (FStar.Seq.Properties.tail s))
;                                         (i - 1) /\
;                                       (forall (return_val:
;                                           FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                     s))).
;                                           return_val == i - 1 ==>
;                                           (forall (any_result:
;                                               FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                         s))).
;                                               f (i - 1) == any_result ==>
;                                               (forall (return_val:
;                                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                         (FStar.Seq.Properties.tail s))).
;                                                   return_val == f (i - 1) ==>
;                                                   f (i - 1) == return_val ==>
;                                                   (forall (any_result: Prims.int).
;                                                       f (i - 1) + 1 == any_result ==>
;                                                       FStar.IntegerIntervals.interval_condition 0
;                                                         (FStar.Seq.Base.length s)
;                                                         (f (i - 1) + 1))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let adapt_index_fun’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___182))
       (HasType @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 uu___182 @x0))
       (HasType
        @x2
        (FStar.Seq.Permutation.index_fun uu___182 @x0 (FStar.Seq.Properties.tail uu___182 @x0 @x1)))
       (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___182 @x0 @x1)))
      ;; def=FStar.Seq.Permutation.fst(102,4-106,28); use=FStar.Seq.Permutation.fst(102,4-106,28)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___182 @x0 @x1)))
         ;; def=FStar.Seq.Permutation.fst(102,4-106,28); use=FStar.Seq.Permutation.fst(102,4-106,28)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (Prims.pure_post
               U_zero
               (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___182 @x0 @x1))))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Seq.Permutation.fst(102,13-106,28)
             (forall ((@x6 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.3)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(102,13-106,28)
            (and
             (implies
              (and
               ;; def=FStar.Seq.Permutation.fst(102,16-102,21); use=FStar.Seq.Permutation.fst(102,16-102,21)
               (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(103,15-103,16)
               (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.Seq.Permutation.fst(100,27-100,43); use=FStar.Seq.Permutation.fst(103,15-103,16)
               (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length uu___182 @x0 @x1))))
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(103,15-103,16)
              (or
               label_1
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(103,15-103,16)
               (BoxBool_proj_0
                (FStar.IntegerIntervals.interval_condition
                 (BoxInt 0)
                 (FStar.Seq.Base.length uu___182 @x0 @x1)
                 @x3))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(102,13-106,28)
              (not
               ;; def=FStar.Seq.Permutation.fst(102,16-102,21); use=FStar.Seq.Permutation.fst(102,16-102,21)
               (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(102,13-106,28)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.bool)
                  ;; def=FStar.Seq.Permutation.fst(102,16-106,28); use=FStar.Seq.Permutation.fst(102,16-106,28)
                  (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                 (and
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(104,20-104,27)
                  (or
                   label_2
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(104,20-104,27)
                   (BoxBool_proj_0
                    (FStar.IntegerIntervals.interval_condition
                     (BoxInt 0)
                     (FStar.Seq.Base.length
                      uu___182
                      @x0
                      (FStar.Seq.Properties.tail uu___182 @x0 @x1))
                     (Prims.op_Subtraction @x4 (BoxInt 1)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(102,13-106,28)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType
                       @x7
                       (FStar.IntegerIntervals.under
                        (FStar.Seq.Base.length
                         uu___182
                         @x0
                         (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(102,13-106,28)
                      (= @x7 (Prims.op_Subtraction @x4 (BoxInt 1))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(102,13-106,28)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (FStar.IntegerIntervals.under
                           (FStar.Seq.Base.length
                            uu___182
                            @x0
                            (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                         ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(102,13-106,28)
                         (= (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1))) @x8))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(102,13-106,28)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType
                             @x9
                             (FStar.IntegerIntervals.under
                              (FStar.Seq.Base.length
                               uu___182
                               @x0
                               (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(102,13-106,28)
                            (= @x9 (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1))))
                            ;; def=FStar.Seq.Permutation.fst(102,13-106,28); use=FStar.Seq.Permutation.fst(102,13-106,28)
                            (= (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1))) @x9))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(102,13-106,28)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.bool)
                               ;; def=FStar.Seq.Permutation.fst(104,18-104,31); use=FStar.Seq.Permutation.fst(104,18-104,31)
                               (=
                                (Prims.op_LessThan
                                 (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                 @x3)
                                @x10))
                              ;; def=FStar.Seq.Permutation.fst(102,4-106,28); use=FStar.Seq.Permutation.fst(102,4-106,28)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x11
                                   (Prims.pure_post
                                    U_zero
                                    (FStar.IntegerIntervals.under
                                     (FStar.Seq.Base.length uu___182 @x0 @x1))))
                                  ;; def=Prims.fst(368,29-368,90); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                  (forall ((@x12 Term))
                                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                    (Valid
                                     ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                     (ApplyTT @x11 @x12))
                                    :pattern ((ApplyTT @x11 @x12))
                                    :qid @query.10)))
                                 ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                 (and
                                  (implies
                                   ;; def=FStar.Seq.Permutation.fst(104,18-104,31); use=FStar.Seq.Permutation.fst(104,18-104,31)
                                   (=
                                    (Prims.op_LessThan
                                     (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                     @x3)
                                    (BoxBool true))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                   (and
                                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(105,17-105,24)
                                    (or
                                     label_3
                                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(105,17-105,24)
                                     (BoxBool_proj_0
                                      (FStar.IntegerIntervals.interval_condition
                                       (BoxInt 0)
                                       (FStar.Seq.Base.length
                                        uu___182
                                        @x0
                                        (FStar.Seq.Properties.tail uu___182 @x0 @x1))
                                       (Prims.op_Subtraction @x4 (BoxInt 1)))))
                                    ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x12
                                         (FStar.IntegerIntervals.under
                                          (FStar.Seq.Base.length
                                           uu___182
                                           @x0
                                           (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                                        ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                        (= @x12 (Prims.op_Subtraction @x4 (BoxInt 1))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x13
                                            (FStar.IntegerIntervals.under
                                             (FStar.Seq.Base.length
                                              uu___182
                                              @x0
                                              (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                                           ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                           (=
                                            (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                            @x13)
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(105,15-105,24)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             (FStar.Seq.Base.length
                                              uu___182
                                              @x0
                                              (FStar.Seq.Properties.tail uu___182 @x0 @x1))
                                             (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1))))))
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(105,15-105,24)
                                          (or
                                           label_4
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(105,15-105,24)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             (FStar.Seq.Base.length uu___182 @x0 @x1)
                                             (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))))))
                                         :qid @query.12)))
                                      :qid @query.11))))
                                  (implies
                                   ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                   (not
                                    ;; def=FStar.Seq.Permutation.fst(104,18-104,31); use=FStar.Seq.Permutation.fst(104,18-104,31)
                                    (=
                                     (Prims.op_LessThan
                                      (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                      @x3)
                                     (BoxBool true)))
                                   ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 Prims.bool)
                                       ;; def=FStar.Seq.Permutation.fst(104,18-106,28); use=FStar.Seq.Permutation.fst(104,18-106,28)
                                       (=
                                        (Prims.op_LessThan
                                         (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                         @x3)
                                        @x12))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                      (and
                                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(106,17-106,24)
                                       (or
                                        label_5
                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(106,17-106,24)
                                        (BoxBool_proj_0
                                         (FStar.IntegerIntervals.interval_condition
                                          (BoxInt 0)
                                          (FStar.Seq.Base.length
                                           uu___182
                                           @x0
                                           (FStar.Seq.Properties.tail uu___182 @x0 @x1))
                                          (Prims.op_Subtraction @x4 (BoxInt 1)))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x13
                                            (FStar.IntegerIntervals.under
                                             (FStar.Seq.Base.length
                                              uu___182
                                              @x0
                                              (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                           (= @x13 (Prims.op_Subtraction @x4 (BoxInt 1))))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x14
                                               (FStar.IntegerIntervals.under
                                                (FStar.Seq.Base.length
                                                 uu___182
                                                 @x0
                                                 (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                                              ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                              (=
                                               (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                               @x14))
                                             ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x15
                                                  (FStar.IntegerIntervals.under
                                                   (FStar.Seq.Base.length
                                                    uu___182
                                                    @x0
                                                    (FStar.Seq.Properties.tail uu___182 @x0 @x1))))
                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                                 (=
                                                  @x15
                                                  (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1))))
                                                 ;; def=FStar.Seq.Permutation.fst(102,13-106,28); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                                 (=
                                                  (ApplyTT @x2 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                                  @x15))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                                (forall ((@x16 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x16 Prims.int)
                                                    ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(102,13-106,28)
                                                    (=
                                                     (Prims.op_Addition
                                                      (ApplyTT
                                                       @x2
                                                       (Prims.op_Subtraction @x4 (BoxInt 1)))
                                                      (BoxInt 1))
                                                     @x16))
                                                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(106,15-106,28)
                                                   (or
                                                    label_6
                                                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(106,15-106,28)
                                                    (BoxBool_proj_0
                                                     (FStar.IntegerIntervals.interval_condition
                                                      (BoxInt 0)
                                                      (FStar.Seq.Base.length uu___182 @x0 @x1)
                                                      (Prims.op_Addition
                                                       (ApplyTT
                                                        @x2
                                                        (Prims.op_Subtraction @x4 (BoxInt 1)))
                                                       (BoxInt 1))))))
                                                  :qid @query.17)))
                                               :qid @query.16)))
                                            :qid @query.15)))
                                         :qid @query.14))))
                                     :qid @query.13)))))
                                :qid @query.9)))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4)))))
           :qid @query.2)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.adapt_index_fun, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Properties.count x (FStar.Seq.Base.create 1 x) == 1 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_singleton_one’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(110,4-110,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(109,10-109,41); use=FStar.Seq.Permutation.fst(110,4-110,6)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(109,10-109,41); use=FStar.Seq.Permutation.fst(110,4-110,6)
               (=
                (FStar.Seq.Properties.count
                 @x0
                 @x1
                 (FStar.Seq.Base.create U_zero @x0 (BoxInt 1) @x1))
                (BoxInt 1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(110,4-110,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(110,4-110,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(110,4-110,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(110,4-110,6)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
           :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.count_singleton_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (x: a) (y: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == y) ==> FStar.Seq.Properties.count x (FStar.Seq.Base.create 1 y) == 0) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_singleton_zero’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(113,4-113,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.Seq.Permutation.fst(112,11-112,18); use=FStar.Seq.Permutation.fst(113,4-113,6)
               (not
                ;; def=FStar.Seq.Permutation.fst(112,11-112,18); use=FStar.Seq.Permutation.fst(113,4-113,6)
                (= @x1 @x2))
               ;; def=FStar.Seq.Permutation.fst(112,23-112,52); use=FStar.Seq.Permutation.fst(113,4-113,6)
               (or
                label_2
                ;; def=FStar.Seq.Permutation.fst(112,23-112,52); use=FStar.Seq.Permutation.fst(113,4-113,6)
                (=
                 (FStar.Seq.Properties.count
                  @x0
                  @x1
                  (FStar.Seq.Base.create U_zero @x0 (BoxInt 1) @x2))
                 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(113,4-113,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(113,4-113,6)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(113,4-113,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(113,4-113,6)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
           :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.count_singleton_zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (s0: FStar.Seq.Base.seq a) (s1: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Base.length s0 == 0 /\
;     (forall (x: a). FStar.Seq.Properties.count x s0 == FStar.Seq.Properties.count x s1) /\
;     (forall (pure_result: Prims.unit). FStar.Seq.Base.length s1 == 0 ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (FStar.Seq.Base.length s1 > 0 == true ==>
;           FStar.Seq.Base.length s1 > 0 /\
;           (forall (any_result: FStar.Seq.Base.seq a).
;               s1 == any_result ==>
;               (forall (any_result: a).
;                   FStar.Seq.Properties.head s1 == any_result ==>
;                   (forall (any_result: Prims.nat).
;                       FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 == any_result ==>
;                       (forall (return_val: Prims.nat).
;                           return_val == FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 ==>
;                           FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 == return_val ==>
;                           (forall (any_result: Prims.bool).
;                               FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 > 0 ==
;                               any_result ==>
;                               (forall (any_result: Prims.prop).
;                                   FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 > 0 ==
;                                   any_result ==>
;                                   FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 > 0 /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Seq.Properties.count (FStar.Seq.Properties.head s1) s1 >
;                                       0 ==>
;                                       k pure_result)))))))) /\
;         (~(FStar.Seq.Base.length s1 > 0 = true) ==>
;           (forall (b: Prims.bool).
;               FStar.Seq.Base.length s1 > 0 == b ==> (forall (any_result: Prims.unit). k any_result))
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal_counts_empty’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Permutation.fst(116,14-116,32); use=FStar.Seq.Permutation.fst(118,4-119,39)
          (= (FStar.Seq.Base.length U_zero @x0 @x1) (BoxInt 0))
          ;; def=FStar.Seq.Permutation.fst(116,36-116,72); use=FStar.Seq.Permutation.fst(118,4-119,39)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.Seq.Permutation.fst(116,47-116,71); use=FStar.Seq.Permutation.fst(118,4-119,39)
             (= (FStar.Seq.Properties.count @x0 @x4 @x1) (FStar.Seq.Properties.count @x0 @x4 @x2)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(118,4-119,39)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(117,14-117,32); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(117,14-117,32); use=FStar.Seq.Permutation.fst(118,4-119,39)
               (= (FStar.Seq.Base.length U_zero @x0 @x2) (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(118,4-119,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(118,4-119,39)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(118,4-119,39)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(118,4-119,39)
             (forall ((@x5 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(118,4-119,39)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(118,4-119,39)
                 (ApplyTT @x3 @x5))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(118,4-119,39)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(118,4-119,39)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.5)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(118,4-119,39)
            (and
             (implies
              ;; def=FStar.Seq.Permutation.fst(118,7-118,24); use=FStar.Seq.Permutation.fst(118,7-118,24)
              (=
               (Prims.op_GreaterThan (FStar.Seq.Base.length U_zero @x0 @x2) (BoxInt 0))
               (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (and
               ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(119,28-119,30)
               (or
                label_3
                ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(119,28-119,30)
                (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
                   ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Permutation.fst(118,4-119,39)
                   (= @x2 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      ;; def=FStar.Seq.Properties.fsti(71,27-71,28); use=FStar.Seq.Permutation.fst(118,4-119,39)
                      (= (FStar.Seq.Properties.head U_zero @x0 @x2) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.nat)
                         ;; def=FStar.Seq.Properties.fsti(71,48-71,51); use=FStar.Seq.Permutation.fst(119,12-119,34)
                         (=
                          (FStar.Seq.Properties.count
                           @x0
                           (FStar.Seq.Properties.head U_zero @x0 @x2)
                           @x2)
                          @x7))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(118,4-119,39)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nat)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(118,4-119,39)
                            (=
                             @x8
                             (FStar.Seq.Properties.count
                              @x0
                              (FStar.Seq.Properties.head U_zero @x0 @x2)
                              @x2))
                            ;; def=FStar.Seq.Permutation.fst(118,4-119,39); use=FStar.Seq.Permutation.fst(118,4-119,39)
                            (=
                             (FStar.Seq.Properties.count
                              @x0
                              (FStar.Seq.Properties.head U_zero @x0 @x2)
                              @x2)
                             @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.bool)
                               ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Permutation.fst(118,4-119,39)
                               (=
                                (Prims.op_GreaterThan
                                 (FStar.Seq.Properties.count
                                  @x0
                                  (FStar.Seq.Properties.head U_zero @x0 @x2)
                                  @x2)
                                 (BoxInt 0))
                                @x9))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.prop)
                                  ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Permutation.fst(118,4-119,39)
                                  (=
                                   (Prims.b2t
                                    (Prims.op_GreaterThan
                                     (FStar.Seq.Properties.count
                                      @x0
                                      (FStar.Seq.Properties.head U_zero @x0 @x2)
                                      @x2)
                                     (BoxInt 0)))
                                   @x10))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                 (and
                                  ;; def=FStar.Seq.Permutation.fst(119,11-119,39); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                  (or
                                   label_4
                                   ;; def=FStar.Seq.Permutation.fst(119,11-119,39); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                   (>
                                    (BoxInt_proj_0
                                     (FStar.Seq.Properties.count
                                      @x0
                                      (FStar.Seq.Properties.head U_zero @x0 @x2)
                                      @x2))
                                    (BoxInt_proj_0 (BoxInt 0))))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.unit)
                                      ;; def=FStar.Seq.Permutation.fst(119,11-119,39); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                      (>
                                       (BoxInt_proj_0
                                        (FStar.Seq.Properties.count
                                         @x0
                                         (FStar.Seq.Properties.head U_zero @x0 @x2)
                                         @x2))
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(119,4-119,10)
                                      (ApplyTT @x4 @x11)))
                                    :qid @query.12))))
                                :qid @query.11)))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (not
               ;; def=FStar.Seq.Permutation.fst(118,7-118,24); use=FStar.Seq.Permutation.fst(118,7-118,24)
               (=
                (Prims.op_GreaterThan (FStar.Seq.Base.length U_zero @x0 @x2) (BoxInt 0))
                (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(118,4-119,39)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Seq.Permutation.fst(118,4-119,39); use=FStar.Seq.Permutation.fst(118,4-119,39)
                  (= (Prims.op_GreaterThan (FStar.Seq.Base.length U_zero @x0 @x2) (BoxInt 0)) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(118,4-119,39)
                     (ApplyTT @x4 @x6)))
                   :qid @query.14)))
                :qid @query.13)))))
           :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.equal_counts_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9d66f4024b4d68a20c027440b979f12e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(120,27-120,56); use=FStar.Seq.Permutation.fst(120,27-120,56)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named refinement_kinding_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(120,27-120,56); use=FStar.Seq.Permutation.fst(120,27-120,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x2))
      ;; def=FStar.Seq.Permutation.fst(120,37-120,53); use=FStar.Seq.Permutation.fst(120,37-120,53)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x2)))
    :qid refinement_interpretation_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named refinement_interpretation_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
; haseq for Tm_refine_9d66f4024b4d68a20c027440b979f12e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(120,27-120,56); use=FStar.Seq.Permutation.fst(120,27-120,56)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0))))
    :qid haseqTm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named haseqTm_refine_9d66f4024b4d68a20c027440b979f12e))
; Encoding query formula : forall (a: Prims.eqtype) (x: FStar.Seq.Base.seq a {FStar.Seq.Base.length x > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Properties.count (FStar.Seq.Properties.head x) x > 0 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_head’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(122,4-122,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(121,10-121,36); use=FStar.Seq.Permutation.fst(122,4-122,6)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(121,10-121,36); use=FStar.Seq.Permutation.fst(122,4-122,6)
               (>
                (BoxInt_proj_0
                 (FStar.Seq.Properties.count @x0 (FStar.Seq.Properties.head U_zero @x0 @x1) @x1))
                (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(122,4-122,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(122,4-122,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(122,4-122,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(122,4-122,6)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
           :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.count_head, 1)
; STATUS: unsat
