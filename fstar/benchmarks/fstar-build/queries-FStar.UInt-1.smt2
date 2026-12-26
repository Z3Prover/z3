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

(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fst(24,4-24,15)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fst(24,4-24,15)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fst(24,4-24,15)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fst(24,4-24,15)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fst(24,4-24,15)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fst(24,4-24,15)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fst(24,4-24,15)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fst(24,4-24,15)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fst(24,4-24,15)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.UInt.size a n /\
;     (forall (pure_result: Prims.unit). FStar.UInt.size (a / b) n ==> p pure_result) ==>
;     (FStar.UInt.size a n ==> a >= 0) /\
;     (forall (any_result: FStar.UInt.uint_t n).
;         a == any_result ==>
;         (FStar.UInt.size b n /\ b <> 0 ==> b > 0) /\
;         (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;             b == any_result ==>
;             (forall (pure_result: Prims.unit).
;                 a / b <= a ==> (forall (any_result: Prims.unit). p any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_size’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt.fsti(153,18-153,28); use=FStar.UInt.fst(60,2-60,41)
          (Valid
           ;; def=FStar.UInt.fsti(153,18-153,28); use=FStar.UInt.fst(60,2-60,41)
           (FStar.UInt.size @x1 @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(60,2-60,41)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fst(60,2-60,41)
              (or
               label_2
               ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fst(60,2-60,41)
               (Valid
                ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fst(60,2-60,41)
                (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(60,2-60,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(60,2-60,41)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(60,2-60,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(60,2-60,41)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(60,2-60,41)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(60,34-60,35)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(60,34-60,35)
            (FStar.UInt.size @x1 @x0))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(60,34-60,35)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(60,34-60,35)
            (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(60,2-60,41)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt.uint_t @x0))
              ;; def=FStar.Math.Lib.fst(33,22-33,23); use=FStar.UInt.fst(60,2-60,41)
              (= @x1 @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(60,2-60,41)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-152,55); use=FStar.UInt.fst(60,36-60,37)
               (and
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(60,36-60,37)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(60,36-60,37)
                 (FStar.UInt.size @x2 @x0))
                ;; def=FStar.UInt.fsti(152,49-152,55); use=FStar.UInt.fst(60,36-60,37)
                (not (= @x2 (BoxInt 0))))
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(60,36-60,37)
               (or
                label_4
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(60,36-60,37)
                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(60,2-60,41)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
                  ;; def=FStar.Math.Lib.fst(33,31-33,32); use=FStar.UInt.fst(60,2-60,41)
                  (= @x2 @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(60,17-60,33)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.UInt.fst(60,17-60,33)
                     (<= (BoxInt_proj_0 (Prims.op_Division @x1 @x2)) (BoxInt_proj_0 @x1)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(60,2-60,41)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(60,2-60,41)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(60,2-60,41)
                        (ApplyTT @x3 @x7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
            :qid @query.3))))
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

; QUERY ID: (FStar.UInt.div_size, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let div_size’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(60,2-60,41)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(59,14-59,15)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(60,2-60,41)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(60,2-60,41)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(59,14-59,15)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(60,2-60,41)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.div_size, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (n > 0 ==> n >= 0) /\
;   (forall (c: FStar.UInt.uint_t n). b <> 0 ==> FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;   FStar.UInt.size a n /\
;   (forall (pure_result: Prims.unit).
;       FStar.UInt.size (a / b) n ==>
;       (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;       (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;           b == any_result ==>
;           (forall (any_result: Prims.int). a / b == any_result ==> FStar.UInt.size (a / b) n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let udiv’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fsti(155,58-156,10)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(156,2-157,7)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(155,68-155,69)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(156,2-157,7)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(156,2-157,7); use=FStar.UInt.fsti(156,2-157,7)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.UInt.uint_t @x0))
           ;; def=FStar.UInt.fsti(155,70-155,76); use=FStar.UInt.fsti(156,2-157,7)
           (not (= @x2 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(156,2-157,7)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(156,2-157,7)
            (FStar.UInt.size @x2 @x0))
           ;; def=FStar.UInt.fsti(155,43-155,49); use=FStar.UInt.fsti(156,2-157,7)
           (not (= @x2 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(155,85-155,86)
          (or
           label_2
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(156,2-157,7)
           (not (= @x2 (BoxInt 0)))))
         :qid @query.1))
       ;; def=FStar.UInt.fsti(153,18-153,28); use=FStar.UInt.fsti(156,2-156,10)
       (or
        label_3
        ;; def=FStar.UInt.fsti(153,18-153,28); use=FStar.UInt.fsti(156,2-156,10)
        (Valid
         ;; def=FStar.UInt.fsti(153,18-153,28); use=FStar.UInt.fsti(156,2-156,10)
         (FStar.UInt.size @x1 @x0)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(156,2-156,10)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fsti(156,2-156,10)
           (Valid
            ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fsti(156,2-156,10)
            (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(156,2-157,7)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-155,49); use=FStar.UInt.fsti(157,6-157,7)
            (and
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(157,6-157,7)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(157,6-157,7)
              (FStar.UInt.size @x2 @x0))
             ;; def=FStar.UInt.fsti(155,43-155,49); use=FStar.UInt.fsti(157,6-157,7)
             (not (= @x2 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(157,6-157,7)
            (or
             label_4
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(157,6-157,7)
             (not (= @x2 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(156,2-157,7)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.UInt.fsti(156,2-157,7); use=FStar.UInt.fsti(156,2-157,7)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(156,2-157,7)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.UInt.fsti(155,58-157,7); use=FStar.UInt.fsti(156,2-157,7)
                  (= (Prims.op_Division @x1 @x2) @x5))
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(157,2-157,7)
                 (or
                  label_5
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(157,2-157,7)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(157,2-157,7)
                   (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0))))
                :qid @query.4)))
             :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.udiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let udiv’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(156,2-157,7)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(155,28-155,29)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(156,2-157,7)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(156,2-157,7)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(155,41-155,42)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(156,2-157,7)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.udiv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a / b == any_result ==>
;           (forall (any_result: Prims.int).
;               a / b * b == any_result ==>
;               (forall (any_result: Prims.int).
;                   a - a / b * b == any_result ==> FStar.UInt.size (a - a / b * b) n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(162,2-162,19)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-161,48); use=FStar.UInt.fsti(162,12-162,13)
        (and
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(162,12-162,13)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(162,12-162,13)
          (FStar.UInt.size @x2 @x0))
         ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt.fsti(162,12-162,13)
         (not (= @x2 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(162,12-162,13)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(162,12-162,13)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(162,2-162,19)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
           ;; def=FStar.UInt.fsti(162,2-162,19); use=FStar.UInt.fsti(162,2-162,19)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(162,2-162,19)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt.fsti(162,2-162,19); use=FStar.UInt.fsti(162,2-162,19)
              (= (Prims.op_Division @x1 @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(162,2-162,19)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.UInt.fsti(162,2-162,19); use=FStar.UInt.fsti(162,2-162,19)
                 (= (Prims.op_Star (Prims.op_Division @x1 @x2) @x2) @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(162,2-162,19)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.int)
                    ;; def=FStar.UInt.fsti(161,57-162,19); use=FStar.UInt.fsti(162,2-162,19)
                    (=
                     (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2))
                     @x6))
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(162,2-162,19)
                   (or
                    label_2
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(162,2-162,19)
                    (Valid
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(162,2-162,19)
                     (FStar.UInt.size
                      (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2))
                      @x0))))
                  :qid @query.4)))
               :qid @query.3)))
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

; QUERY ID: (FStar.UInt.mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(165,51-165,52)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(165,51-165,52)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(165,51-165,52)
        (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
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

; QUERY ID: (FStar.UInt.eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ne’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(166,51-166,52)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(166,51-166,52)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(166,51-166,52)
        (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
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

; QUERY ID: (FStar.UInt.ne, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Modulus (Term Term) Term)
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.nat) (a: Prims.int).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 m > 0 ==> Prims.pow2 m <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 m ==>
;       (forall (any_result: Prims.int).
;           a % Prims.pow2 m == any_result ==> FStar.UInt.size (a % Prims.pow2 m) m))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let to_uint_t’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.int))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(174,49-174,59)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(174,53-174,59)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(174,53-174,59)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(174,53-174,59)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(174,49-174,59)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(174,49-174,59)
           (= @x2 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(174,49-174,59)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.int)
              ;; def=FStar.UInt.fsti(174,36-174,59); use=FStar.UInt.fsti(174,49-174,59)
              (= (Prims.op_Modulus @x1 (Prims.pow2 @x0)) @x3))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(174,49-174,59)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(174,49-174,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(174,49-174,59)
               (FStar.UInt.size (Prims.op_Modulus @x1 (Prims.pow2 @x0)) @x0))))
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

; QUERY ID: (FStar.UInt.to_uint_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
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
; haseq for Tm_refine_150c87740acaa31f788a9e84dd5820c2
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))))
    :qid haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero Prims.bool))
      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(31,36-31,50)
      (= (FStar.Seq.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2)))
    :qid refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
; free var typing
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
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
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_0 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_0 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0))
; num : FStar.UInt.uint_t n (FStar.UInt.uint_t n)
(declare-fun x_f1b5a01b82bfc8834ea3331851ee22e1_1 () Term)
; binder_x_f1b5a01b82bfc8834ea3331851ee22e1_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_f1b5a01b82bfc8834ea3331851ee22e1_1
   (FStar.UInt.uint_t x_bb4e1c9af0265270f8e7a5f250f730e2_0))
  :named binder_x_f1b5a01b82bfc8834ea3331851ee22e1_1))
(declare-fun Tm_refine_fb865aee55fc879214a92318fbf90b34 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fb865aee55fc879214a92318fbf90b34))
  :named refinement_kinding_Tm_refine_fb865aee55fc879214a92318fbf90b34))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
      (or
       ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(182,2-183,66)
       (Valid
        ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(182,2-183,66)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x2 x_bb4e1c9af0265270f8e7a5f250f730e2_0))
       ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
       (and
        ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(181,17-181,18)
        (Valid
         ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(181,17-181,18)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          @x2
          x_bb4e1c9af0265270f8e7a5f250f730e2_0))
        ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(182,2-183,66)
        (Valid
         ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(182,2-183,66)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.UInt.uint_t @x2)
          (FStar.UInt.uint_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
          @x1
          x_f1b5a01b82bfc8834ea3331851ee22e1_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x2)))
    :qid refinement_interpretation_Tm_refine_fb865aee55fc879214a92318fbf90b34))
  :named refinement_interpretation_Tm_refine_fb865aee55fc879214a92318fbf90b34))
; haseq for Tm_refine_fb865aee55fc879214a92318fbf90b34
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x0))))
    :qid haseqTm_refine_fb865aee55fc879214a92318fbf90b34))
  :named haseqTm_refine_fb865aee55fc879214a92318fbf90b34))
(declare-fun FStar.UInt.to_vec (Term Term) Term)

; num: uint_t n {n << n \/ n === n /\ num << num} -> bv_t n
(declare-fun Tm_arrow_347b7cd28900b62b32b529a619bc0d02 () Term)
; kinding_Tm_arrow_347b7cd28900b62b32b529a619bc0d02
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_347b7cd28900b62b32b529a619bc0d02 (Tm_type U_zero))
  :named kinding_Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_347b7cd28900b62b32b529a619bc0d02)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
    :qid FStar.UInt_pre_typing_Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
  :named FStar.UInt_pre_typing_Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
; interpretation_Tm_arrow_347b7cd28900b62b32b529a619bc0d02
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_347b7cd28900b62b32b529a619bc0d02)
     (and
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (FStar.BitVector.bv_t @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.UInt_interpretation_Tm_arrow_347b7cd28900b62b32b529a619bc0d02.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(181,17-183,66)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt_interpretation_Tm_arrow_347b7cd28900b62b32b529a619bc0d02.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
    :qid FStar.UInt_interpretation_Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
  :named FStar.UInt_interpretation_Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
(declare-fun FStar.UInt.to_vec@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.UInt.to_vec@tok @x0) @x1) (FStar.UInt.to_vec @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.UInt.to_vec@tok @x0) @x1))
    :qid token_correspondence_FStar.UInt.to_vec))
  :named token_correspondence_FStar.UInt.to_vec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.UInt.to_vec@tok Tm_arrow_347b7cd28900b62b32b529a619bc0d02))
     ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.UInt.to_vec@tok @x1) @x2) (FStar.UInt.to_vec @x1 @x2))
       :pattern ((FStar.UInt.to_vec @x1 @x2))
       :qid function_token_typing_FStar.UInt.to_vec.1)))
    :pattern ((ApplyTT @x0 FStar.UInt.to_vec@tok))
    :qid function_token_typing_FStar.UInt.to_vec))
  :named function_token_typing_FStar.UInt.to_vec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (Tm_refine_fb865aee55fc879214a92318fbf90b34 @x0)))
     (HasType (FStar.UInt.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid typing_FStar.UInt.to_vec))
  :named typing_FStar.UInt.to_vec))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,15-183,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.UInt.uint_t (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,15-183,21)
      ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,15-183,21)
      (or
       ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,15-183,21)
       (Valid
        ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,15-183,21)
        (Prims.precedes
         U_zero
         U_zero
         Prims.nat
         Prims.nat
         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
         x_bb4e1c9af0265270f8e7a5f250f730e2_0))
       ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,15-183,21)
       (and
        ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(183,15-183,21)
        (Valid
         ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(183,15-183,21)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
          x_bb4e1c9af0265270f8e7a5f250f730e2_0))
        ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,15-183,21)
        (Valid
         ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,15-183,21)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.UInt.uint_t (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
          (FStar.UInt.uint_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
          @x1
          x_f1b5a01b82bfc8834ea3331851ee22e1_1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
    :qid refinement_interpretation_Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
  :named refinement_interpretation_Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
; haseq for Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.UInt.uint_t (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))))
  :named haseqTm_refine_027f0844065ec4a2c7b641bb01bbbcb1))
; Encoding query formula : forall (k: Prims.pure_post (FStar.BitVector.bv_t n)).
;   (forall (x: FStar.BitVector.bv_t n). {:pattern Prims.guard_free (k x)} k x) ==>
;   (n = 0 == true ==> FStar.Seq.Base.length seq![] = 0 ==> FStar.Seq.Base.length seq![] = n) /\
;   (~(n = 0 = true) ==>
;     (forall (b: Prims.bool).
;         n = 0 == b ==>
;         n - 1 >= 0 /\
;         (forall (return_val: Prims.nat).
;             return_val == n - 1 ==>
;             FStar.UInt.size (num / 2) (n - 1) /\ (n - 1 << n \/ n - 1 === n /\ num / 2 << num) /\
;             (forall (return_val:
;                 num: FStar.UInt.uint_t (n - 1) {n - 1 << n \/ n - 1 === n /\ num << num}).
;                 return_val == num / 2 ==>
;                 (forall (any_result: FStar.BitVector.bv_t (n - 1)).
;                     FStar.UInt.to_vec (num / 2) == any_result ==>
;                     (forall (return_val: FStar.BitVector.bv_t (n - 1)).
;                         return_val == FStar.UInt.to_vec (num / 2) ==>
;                         FStar.UInt.to_vec (num / 2) == return_val ==>
;                         (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                             FStar.Seq.Base.append (FStar.UInt.to_vec (num / 2))
;                               (FStar.Seq.Base.create 1 (num % 2 = 1)) ==
;                             any_result ==>
;                             FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.UInt.to_vec (num / 2
;                                       ))
;                                   (FStar.Seq.Base.create 1 (num % 2 = 1))) =
;                             n)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec to_vec’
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
       (HasType
        @x0
        (Prims.pure_post U_zero (FStar.BitVector.bv_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.UInt.fsti(182,2-183,66)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(182,2-183,66)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(182,2-183,66)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fsti(182,2-183,66)
      (and
       (implies
        (and
         ;; def=FStar.UInt.fsti(182,5-182,10); use=FStar.UInt.fsti(182,5-182,10)
         (=
          (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
          (BoxBool true))
         ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.UInt.fsti(182,16-182,27)
         (=
          (FStar.Seq.Base.length U_zero Prims.bool (FStar.Seq.Base.empty U_zero Prims.bool))
          (BoxInt 0)))
        ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(182,16-182,27)
        (or
         label_1
         ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(182,16-182,27)
         (=
          (FStar.Seq.Base.length U_zero Prims.bool (FStar.Seq.Base.empty U_zero Prims.bool))
          x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fsti(182,2-183,66)
        (not
         ;; def=FStar.UInt.fsti(182,5-182,10); use=FStar.UInt.fsti(182,5-182,10)
         (=
          (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
          (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fsti(182,2-183,66)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=FStar.UInt.fsti(182,5-183,66); use=FStar.UInt.fsti(182,5-183,66)
            (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0)) @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(182,2-183,66)
           (and
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(183,23-183,30)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(183,23-183,30)
             (>=
              (BoxInt_proj_0 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
              (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(182,2-183,66)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(182,2-183,66)
                (= @x2 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(182,2-183,66)
               (and
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(183,31-183,40)
                (or
                 label_3
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(183,31-183,40)
                 (Valid
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(183,31-183,40)
                  (FStar.UInt.size
                   (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))))
                ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,31-183,40)
                (or
                 label_4
                 ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,31-183,40)
                 (Valid
                  ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,31-183,40)
                  (Prims.precedes
                   U_zero
                   U_zero
                   Prims.nat
                   Prims.nat
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                   x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                 ;; def=FStar.UInt.fsti(181,17-183,66); use=FStar.UInt.fsti(183,31-183,40)
                 (and
                  ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(183,31-183,40)
                  (Valid
                   ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fsti(183,31-183,40)
                   (Prims.op_Equals_Equals_Equals
                    U_zero
                    Prims.nat
                    Prims.nat
                    (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                    x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                  ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,31-183,40)
                  (Valid
                   ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(183,31-183,40)
                   (Prims.precedes
                    U_zero
                    U_zero
                    (FStar.UInt.uint_t
                     (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                    (FStar.UInt.uint_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                    (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))
                    x_f1b5a01b82bfc8834ea3331851ee22e1_1))))
                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(182,2-183,66)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_refine_027f0844065ec4a2c7b641bb01bbbcb1)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(182,2-183,66)
                    (= @x3 (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(182,2-183,66)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType
                        @x4
                        (FStar.BitVector.bv_t
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                       ;; def=FStar.UInt.fsti(181,45-183,41); use=FStar.UInt.fsti(183,14-183,41)
                       (=
                        (FStar.UInt.to_vec
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                         (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2)))
                        @x4))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(182,2-183,66)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.BitVector.bv_t
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(182,2-183,66)
                          (=
                           @x5
                           (FStar.UInt.to_vec
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                            (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))))
                          ;; def=FStar.UInt.fsti(182,2-183,66); use=FStar.UInt.fsti(182,2-183,66)
                          (=
                           (FStar.UInt.to_vec
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                            (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2)))
                           @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(182,2-183,66)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (FStar.Seq.Base.seq U_zero Prims.bool))
                             ;; def=FStar.UInt.fsti(181,45-183,66); use=FStar.UInt.fsti(182,2-183,66)
                             (=
                              (FStar.Seq.Base.append
                               U_zero
                               Prims.bool
                               (FStar.UInt.to_vec
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                 (BoxInt 1))
                                (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2)))
                               (FStar.Seq.Base.create
                                U_zero
                                Prims.bool
                                (BoxInt 1)
                                (Prims.op_Equality
                                 Prims.int
                                 (Prims.op_Modulus x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))
                                 (BoxInt 1))))
                              @x6))
                            ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(183,7-183,66)
                            (or
                             label_5
                             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(183,7-183,66)
                             (=
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.UInt.to_vec
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                  (BoxInt 1))
                                 (Prims.op_Division x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2)))
                                (FStar.Seq.Base.create
                                 U_zero
                                 Prims.bool
                                 (BoxInt 1)
                                 (Prims.op_Equality
                                  Prims.int
                                  (Prims.op_Modulus x_f1b5a01b82bfc8834ea3331851ee22e1_1 (BoxInt 2))
                                  (BoxInt 1)))))
                              x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4))))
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

; QUERY ID: (FStar.UInt.to_vec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
(push) ;; push{1
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_0 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_0 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0))
; vec : FStar.BitVector.bv_t n (FStar.BitVector.bv_t n)
(declare-fun x_29dc57e10d1244ea9dcc6bf0b19a81b2_1 () Term)
; binder_x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
   (FStar.BitVector.bv_t x_bb4e1c9af0265270f8e7a5f250f730e2_0))
  :named binder_x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))
(declare-fun Tm_refine_42dad869288abf75b0d5560ce1cc449b (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_42dad869288abf75b0d5560ce1cc449b))
  :named refinement_kinding_Tm_refine_42dad869288abf75b0d5560ce1cc449b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.BitVector.bv_t @x2))
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
      (or
       ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
       (Valid
        ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x2 x_bb4e1c9af0265270f8e7a5f250f730e2_0))
       ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
       (and
        ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(185,19-185,20)
        (Valid
         ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(185,19-185,20)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          @x2
          x_bb4e1c9af0265270f8e7a5f250f730e2_0))
        ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
        (Valid
         ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.BitVector.bv_t @x2)
          (FStar.BitVector.bv_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
          @x1
          x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x2)))
    :qid refinement_interpretation_Tm_refine_42dad869288abf75b0d5560ce1cc449b))
  :named refinement_interpretation_Tm_refine_42dad869288abf75b0d5560ce1cc449b))
; haseq for Tm_refine_42dad869288abf75b0d5560ce1cc449b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x0)))
     (Valid (Prims.hasEq U_zero (FStar.BitVector.bv_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x0))))
    :qid haseqTm_refine_42dad869288abf75b0d5560ce1cc449b))
  :named haseqTm_refine_42dad869288abf75b0d5560ce1cc449b))
(declare-fun FStar.UInt.from_vec (Term Term) Term)

; vec: bv_t n {n << n \/ n === n /\ vec << vec} -> uint_t n
(declare-fun Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21 () Term)
; kinding_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21 (Tm_type U_zero))
  :named kinding_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
    :qid FStar.UInt_pre_typing_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
  :named FStar.UInt_pre_typing_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
; interpretation_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21)
     (and
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (FStar.UInt.uint_t @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.UInt_interpretation_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(185,19-187,89)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt_interpretation_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
    :qid FStar.UInt_interpretation_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
  :named FStar.UInt_interpretation_Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
(declare-fun FStar.UInt.from_vec@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.UInt.from_vec@tok @x0) @x1) (FStar.UInt.from_vec @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.UInt.from_vec@tok @x0) @x1))
    :qid token_correspondence_FStar.UInt.from_vec))
  :named token_correspondence_FStar.UInt.from_vec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.UInt.from_vec@tok Tm_arrow_f6254f7ea0e3be17554cbdf7c07adc21))
     ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.UInt.from_vec@tok @x1) @x2) (FStar.UInt.from_vec @x1 @x2))
       :pattern ((FStar.UInt.from_vec @x1 @x2))
       :qid function_token_typing_FStar.UInt.from_vec.1)))
    :pattern ((ApplyTT @x0 FStar.UInt.from_vec@tok))
    :qid function_token_typing_FStar.UInt.from_vec))
  :named function_token_typing_FStar.UInt.from_vec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (Tm_refine_42dad869288abf75b0d5560ce1cc449b @x0)))
     (HasType (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid typing_FStar.UInt.from_vec))
  :named typing_FStar.UInt.from_vec))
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
(declare-fun Tm_refine_eb982cd73ef286dbb95754e9528aaca6 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_eb982cd73ef286dbb95754e9528aaca6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_eb982cd73ef286dbb95754e9528aaca6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.UInt.fsti(187,30-187,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_eb982cd73ef286dbb95754e9528aaca6)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0
       (Prims.op_LessThanOrEqual
        @x1
        (FStar.Seq.Base.length U_zero Prims.bool x_29dc57e10d1244ea9dcc6bf0b19a81b2_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_eb982cd73ef286dbb95754e9528aaca6))
    :qid refinement_interpretation_Tm_refine_eb982cd73ef286dbb95754e9528aaca6))
  :named refinement_interpretation_Tm_refine_eb982cd73ef286dbb95754e9528aaca6))
; haseq for Tm_refine_eb982cd73ef286dbb95754e9528aaca6
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_eb982cd73ef286dbb95754e9528aaca6))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_eb982cd73ef286dbb95754e9528aaca6))
(declare-fun Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,11-187,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.BitVector.bv_t (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,11-187,19)
      ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,11-187,19)
      (or
       ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,11-187,19)
       (Valid
        ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,11-187,19)
        (Prims.precedes
         U_zero
         U_zero
         Prims.nat
         Prims.nat
         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
         x_bb4e1c9af0265270f8e7a5f250f730e2_0))
       ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,11-187,19)
       (and
        ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(187,11-187,19)
        (Valid
         ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(187,11-187,19)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
          x_bb4e1c9af0265270f8e7a5f250f730e2_0))
        ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,11-187,19)
        (Valid
         ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,11-187,19)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.BitVector.bv_t
           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
          (FStar.BitVector.bv_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
          @x1
          x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
    :qid refinement_interpretation_Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
  :named refinement_interpretation_Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
; haseq for Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.BitVector.bv_t (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))))
  :named haseqTm_refine_3b1c2b394a3539db64bfce9ffdf0ef68))
(declare-fun Tm_refine_df3247c3759949c7b38d653fdd677448 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_df3247c3759949c7b38d653fdd677448 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_df3247c3759949c7b38d653fdd677448))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.UInt.fsti(187,57-187,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_df3247c3759949c7b38d653fdd677448)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(187,57-187,62)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero Prims.bool x_29dc57e10d1244ea9dcc6bf0b19a81b2_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_df3247c3759949c7b38d653fdd677448))
    :qid refinement_interpretation_Tm_refine_df3247c3759949c7b38d653fdd677448))
  :named refinement_interpretation_Tm_refine_df3247c3759949c7b38d653fdd677448))
; haseq for Tm_refine_df3247c3759949c7b38d653fdd677448
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_df3247c3759949c7b38d653fdd677448))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_df3247c3759949c7b38d653fdd677448))
; Encoding query formula : forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;   (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)} k x) ==>
;   (n = 0 == true ==> FStar.UInt.size 0 n) /\
;   (~(n = 0 = true) ==>
;     (forall (b: Prims.bool).
;         n = 0 == b ==>
;         n - 1 >= 0 /\
;         (forall (return_val: Prims.nat).
;             return_val == n - 1 ==>
;             n - 1 >= 0 /\ 0 <= n - 1 && n - 1 <= FStar.Seq.Base.length vec /\
;             (forall (return_val: j: Prims.nat{0 <= j && j <= FStar.Seq.Base.length vec}).
;                 return_val == n - 1 ==>
;                 (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                     FStar.Seq.Base.slice vec 0 (n - 1) == any_result ==>
;                     FStar.Seq.Base.length (FStar.Seq.Base.slice vec 0 (n - 1)) = n - 1 /\
;                     (n - 1 << n \/ n - 1 === n /\ FStar.Seq.Base.slice vec 0 (n - 1) << vec) /\
;                     (forall (return_val:
;                         vec: FStar.BitVector.bv_t (n - 1) {n - 1 << n \/ n - 1 === n /\ vec << vec})
;                       .
;                         return_val == FStar.Seq.Base.slice vec 0 (n - 1) ==>
;                         FStar.Seq.Base.slice vec 0 (n - 1) == return_val ==>
;                         (forall (any_result: FStar.UInt.uint_t (n - 1)).
;                             FStar.UInt.from_vec (FStar.Seq.Base.slice vec 0 (n - 1)) == any_result ==>
;                             (forall (return_val: FStar.UInt.uint_t (n - 1)).
;                                 return_val ==
;                                 FStar.UInt.from_vec (FStar.Seq.Base.slice vec 0 (n - 1)) ==>
;                                 FStar.UInt.from_vec (FStar.Seq.Base.slice vec 0 (n - 1)) ==
;                                 return_val ==>
;                                 (forall (any_result: Prims.int).
;                                     2 * FStar.UInt.from_vec (FStar.Seq.Base.slice vec 0 (n - 1)) ==
;                                     any_result ==>
;                                     n - 1 >= 0 /\ n - 1 < FStar.Seq.Base.length vec /\
;                                     (forall (return_val:
;                                         i: Prims.nat{i < FStar.Seq.Base.length vec}).
;                                         return_val == n - 1 ==>
;                                         (forall (any_result: Prims.bool).
;                                             FStar.Seq.Base.index vec (n - 1) == any_result ==>
;                                             (forall (k: Prims.pure_post Prims.int).
;                                                 (forall (x: Prims.int).
;                                                     {:pattern Prims.guard_free (k x)}
;                                                     ((match FStar.Seq.Base.index vec (n - 1) with
;                                                         | true -> 1
;                                                         | _ -> 0) ==
;                                                       x ==>
;                                                       (forall (any_result: Prims.int).
;                                                           2 *
;                                                           FStar.UInt.from_vec (FStar.Seq.Base.slice vec
;                                                                 0
;                                                                 (n - 1)) +
;                                                           (match
;                                                               FStar.Seq.Base.index vec (n - 1)
;                                                             with
;                                                             | true -> 1
;                                                             | _ -> 0) ==
;                                                           any_result ==>
;                                                           FStar.UInt.size (2 *
;                                                               FStar.UInt.from_vec (FStar.Seq.Base.slice
;                                                                     vec
;                                                                     0
;                                                                     (n - 1)) +
;                                                               (match
;                                                                   FStar.Seq.Base.index vec (n - 1)
;                                                                 with
;                                                                 | true -> 1
;                                                                 | _ -> 0))
;                                                             n)) ==>
;                                                     k x) ==>
;                                                 (FStar.Seq.Base.index vec (n - 1) == true ==>
;                                                   (forall (any_result: Prims.int). k any_result)) /\
;                                                 (~(FStar.Seq.Base.index vec (n - 1) = true) ==>
;                                                   (forall (b: Prims.bool).
;                                                       FStar.Seq.Base.index vec (n - 1) == b ==>
;                                                       (forall (any_result: Prims.int). k any_result)
;                                                   ))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec from_vec’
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
       (HasType
        @x0
        (Prims.pure_post U_zero (FStar.UInt.uint_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.UInt.fsti(186,2-187,89)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(186,2-187,89)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(186,2-187,89)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fsti(186,2-187,89)
      (and
       (implies
        ;; def=FStar.UInt.fsti(186,5-186,10); use=FStar.UInt.fsti(186,5-186,10)
        (=
         (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
         (BoxBool true))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(186,16-186,17)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(186,16-186,17)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(186,16-186,17)
          (FStar.UInt.size (BoxInt 0) x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fsti(186,2-187,89)
        (not
         ;; def=FStar.UInt.fsti(186,5-186,10); use=FStar.UInt.fsti(186,5-186,10)
         (=
          (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
          (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fsti(186,2-187,89)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=FStar.UInt.fsti(186,5-187,89); use=FStar.UInt.fsti(186,5-187,89)
            (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0)) @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(186,2-187,89)
           (and
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,21-187,28)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,21-187,28)
             (>=
              (BoxInt_proj_0 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
              (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(186,2-187,89)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(186,2-187,89)
                (= @x2 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(186,2-187,89)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,42-187,49)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,42-187,49)
                 (>=
                  (BoxInt_proj_0
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                  (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.UInt.fsti(187,42-187,49); use=FStar.UInt.fsti(187,42-187,49)
                (or
                 label_4
                 (BoxBool_proj_0
                  (Prims.op_LessThanOrEqual
                   (BoxInt 0)
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))))
                ;; def=FStar.UInt.fsti(187,42-187,49); use=FStar.UInt.fsti(187,42-187,49)
                (or
                 label_5
                 (BoxBool_proj_0
                  (Prims.op_LessThanOrEqual
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                   (FStar.Seq.Base.length U_zero Prims.bool x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))))
                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(186,2-187,89)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_refine_eb982cd73ef286dbb95754e9528aaca6)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(186,2-187,89)
                    (= @x3 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (FStar.Seq.Base.seq U_zero Prims.bool))
                       ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(186,2-187,89)
                       (=
                        (FStar.Seq.Base.slice
                         U_zero
                         Prims.bool
                         x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                         (BoxInt 0)
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(186,2-187,89)
                      (and
                       ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(187,29-187,50)
                       (or
                        label_6
                        ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fsti(187,29-187,50)
                        (=
                         (FStar.Seq.Base.length
                          U_zero
                          Prims.bool
                          (FStar.Seq.Base.slice
                           U_zero
                           Prims.bool
                           x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                           (BoxInt 0)
                           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                       ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,29-187,50)
                       (or
                        label_7
                        ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,29-187,50)
                        (Valid
                         ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,29-187,50)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                          x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                        ;; def=FStar.UInt.fsti(185,19-187,89); use=FStar.UInt.fsti(187,29-187,50)
                        (and
                         ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(187,29-187,50)
                         (Valid
                          ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fsti(187,29-187,50)
                          (Prims.op_Equals_Equals_Equals
                           U_zero
                           Prims.nat
                           Prims.nat
                           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                           x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                         ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,29-187,50)
                         (Valid
                          ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(187,29-187,50)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.BitVector.bv_t
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                           (FStar.BitVector.bv_t x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                           (FStar.Seq.Base.slice
                            U_zero
                            Prims.bool
                            x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                            (BoxInt 0)
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                           x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(186,2-187,89)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Tm_refine_3b1c2b394a3539db64bfce9ffdf0ef68)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(186,2-187,89)
                           (=
                            @x5
                            (FStar.Seq.Base.slice
                             U_zero
                             Prims.bool
                             x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                             (BoxInt 0)
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                           ;; def=FStar.UInt.fsti(185,27-187,50); use=FStar.UInt.fsti(186,2-187,89)
                           (=
                            (FStar.Seq.Base.slice
                             U_zero
                             Prims.bool
                             x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                             (BoxInt 0)
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                            @x5))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (FStar.UInt.uint_t
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                 (BoxInt 1))))
                              ;; def=FStar.UInt.fsti(185,45-187,50); use=FStar.UInt.fsti(187,11-187,50)
                              (=
                               (FStar.UInt.from_vec
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                 (BoxInt 1))
                                (FStar.Seq.Base.slice
                                 U_zero
                                 Prims.bool
                                 x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                 (BoxInt 0)
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                  (BoxInt 1))))
                               @x6))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(186,2-187,89)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (FStar.UInt.uint_t
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                    (BoxInt 1))))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(186,2-187,89)
                                 (=
                                  @x7
                                  (FStar.UInt.from_vec
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                    (BoxInt 1))
                                   (FStar.Seq.Base.slice
                                    U_zero
                                    Prims.bool
                                    x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                    (BoxInt 0)
                                    (Prims.op_Subtraction
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                     (BoxInt 1)))))
                                 ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
                                 (=
                                  (FStar.UInt.from_vec
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                    (BoxInt 1))
                                   (FStar.Seq.Base.slice
                                    U_zero
                                    Prims.bool
                                    x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                    (BoxInt 0)
                                    (Prims.op_Subtraction
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                     (BoxInt 1))))
                                  @x7))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Prims.int)
                                    ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
                                    (=
                                     (Prims.op_Star
                                      (BoxInt 2)
                                      (FStar.UInt.from_vec
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                        (BoxInt 1))
                                       (FStar.Seq.Base.slice
                                        U_zero
                                        Prims.bool
                                        x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                        (BoxInt 0)
                                        (Prims.op_Subtraction
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                         (BoxInt 1)))))
                                     @x8))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(186,2-187,89)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,67-187,74)
                                    (or
                                     label_8
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(187,67-187,74)
                                     (>=
                                      (BoxInt_proj_0
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                        (BoxInt 1)))
                                      (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(187,67-187,74)
                                    (or
                                     label_9
                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(187,67-187,74)
                                     (<
                                      (BoxInt_proj_0
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                        (BoxInt 1)))
                                      (BoxInt_proj_0
                                       (FStar.Seq.Base.length
                                        U_zero
                                        Prims.bool
                                        x_29dc57e10d1244ea9dcc6bf0b19a81b2_1))))
                                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(186,2-187,89)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Tm_refine_df3247c3759949c7b38d653fdd677448)
                                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(186,2-187,89)
                                        (=
                                         @x9
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                          (BoxInt 1))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.bool)
                                           ;; def=FStar.UInt.fsti(187,57-187,74); use=FStar.UInt.fsti(187,57-187,74)
                                           (=
                                            (FStar.Seq.Base.index
                                             U_zero
                                             Prims.bool
                                             x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                             (Prims.op_Subtraction
                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                              (BoxInt 1)))
                                            @x10))
                                          ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fsti(186,2-187,89)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 (Prims.pure_post U_zero Prims.int))
                                              ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fsti(186,2-187,89)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (implies
                                                  ;; def=FStar.UInt.fsti(186,2-187,89); use=FStar.UInt.fsti(186,2-187,89)
                                                  (=
                                                   (let
                                                     ((@lb13
                                                       (FStar.Seq.Base.index
                                                        U_zero
                                                        Prims.bool
                                                        x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                        (Prims.op_Subtraction
                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                         (BoxInt 1)))))
                                                    (ite
                                                     (= @lb13 (BoxBool true))
                                                     (BoxInt 1)
                                                     (BoxInt 0)))
                                                   @x12)
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x13 Prims.int)
                                                      ;; def=FStar.UInt.fsti(185,45-187,89); use=FStar.UInt.fsti(186,2-187,89)
                                                      (=
                                                       (Prims.op_Addition
                                                        (Prims.op_Star
                                                         (BoxInt 2)
                                                         (FStar.UInt.from_vec
                                                          (Prims.op_Subtraction
                                                           x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                           (BoxInt 1))
                                                          (FStar.Seq.Base.slice
                                                           U_zero
                                                           Prims.bool
                                                           x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                           (BoxInt 0)
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1)))))
                                                        (let
                                                          ((@lb14
                                                            (FStar.Seq.Base.index
                                                             U_zero
                                                             Prims.bool
                                                             x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                             (Prims.op_Subtraction
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (BoxInt 1)))))
                                                         (ite
                                                          (= @lb14 (BoxBool true))
                                                          (BoxInt 1)
                                                          (BoxInt 0))))
                                                       @x13))
                                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(187,7-187,89)
                                                     (or
                                                      label_10
                                                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(187,7-187,89)
                                                      (Valid
                                                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(187,7-187,89)
                                                       (FStar.UInt.size
                                                        (Prims.op_Addition
                                                         (Prims.op_Star
                                                          (BoxInt 2)
                                                          (FStar.UInt.from_vec
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1))
                                                           (FStar.Seq.Base.slice
                                                            U_zero
                                                            Prims.bool
                                                            x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                            (BoxInt 0)
                                                            (Prims.op_Subtraction
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                             (BoxInt 1)))))
                                                         (let
                                                           ((@lb14
                                                             (FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                              (Prims.op_Subtraction
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (BoxInt 1)))))
                                                          (ite
                                                           (= @lb14 (BoxBool true))
                                                           (BoxInt 1)
                                                           (BoxInt 0))))
                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
                                                    :qid @query.14)))
                                                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(186,2-187,89)
                                                 (Valid
                                                  ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fsti(186,2-187,89)
                                                  (ApplyTT @x11 @x12)))
                                                :weight 0
                                                :pattern ((ApplyTT @x11 @x12))
                                                :qid @query.13)))
                                             ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fsti(186,2-187,89)
                                             (and
                                              (implies
                                               ;; def=FStar.UInt.fsti(187,57-187,74); use=FStar.UInt.fsti(187,57-187,74)
                                               (=
                                                (FStar.Seq.Base.index
                                                 U_zero
                                                 Prims.bool
                                                 x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                 (Prims.op_Subtraction
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                  (BoxInt 1)))
                                                (BoxBool true))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (HasType @x12 Prims.int)
                                                  ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                  (Valid
                                                   ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                   (ApplyTT @x11 @x12)))
                                                 :qid @query.15)))
                                              (implies
                                               ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fsti(186,2-187,89)
                                               (not
                                                ;; def=FStar.UInt.fsti(187,57-187,74); use=FStar.UInt.fsti(187,57-187,74)
                                                (=
                                                 (FStar.Seq.Base.index
                                                  U_zero
                                                  Prims.bool
                                                  x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                  (Prims.op_Subtraction
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                   (BoxInt 1)))
                                                 (BoxBool true)))
                                               ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fsti(186,2-187,89)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x12 Prims.bool)
                                                   ;; def=FStar.UInt.fsti(187,57-187,88); use=FStar.UInt.fsti(187,57-187,88)
                                                   (=
                                                    (FStar.Seq.Base.index
                                                     U_zero
                                                     Prims.bool
                                                     x_29dc57e10d1244ea9dcc6bf0b19a81b2_1
                                                     (Prims.op_Subtraction
                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                      (BoxInt 1)))
                                                    @x12))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (HasType @x13 Prims.int)
                                                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                     (Valid
                                                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fsti(186,2-187,89)
                                                      (ApplyTT @x11 @x13)))
                                                    :qid @query.17)))
                                                 :qid @query.16)))))
                                            :qid @query.12)))
                                         :qid @query.11)))
                                      :qid @query.10))))
                                  :qid @query.9)))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4))))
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

; QUERY ID: (FStar.UInt.from_vec, 1)
; STATUS: unsat
