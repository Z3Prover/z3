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
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun FStar.UInt8.t (Dummy_sort) Term)
(declare-fun FStar.UInt8.uint_to_t (Term) Term)
(declare-fun FStar.UInt8.v (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_25c72d704900d626b30894312c325451 (Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt8.t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(47,8-47,9); use=FStar.UInt8.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt8.t @u0)))
    :pattern ((FStar.UInt8.t @u0))
    :qid constructor_distinct_FStar.UInt8.t))
  :named constructor_distinct_FStar.UInt8.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_25c72d704900d626b30894312c325451
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_25c72d704900d626b30894312c325451 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_25c72d704900d626b30894312c325451 @x0))))
    :qid haseqTm_refine_25c72d704900d626b30894312c325451))
  :named haseqTm_refine_25c72d704900d626b30894312c325451))
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
; Lemma: FStar.UInt8.uv_inv
;;; Fact-ids: Name FStar.UInt8.uv_inv; Namespace FStar.UInt8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt8.t Dummy_value))
     ;; def=FStar.UInt8.fsti(63,11-63,33); use=FStar.UInt8.fsti(63,11-63,33)
     (= (FStar.UInt8.uint_to_t (FStar.UInt8.v @x0)) @x0))
    :pattern ((FStar.UInt8.v @x0))
    :qid lemma_FStar.UInt8.uv_inv))
  :named lemma_FStar.UInt8.uv_inv))
; Lemma: FStar.UInt8.vu_inv
;;; Fact-ids: Name FStar.UInt8.vu_inv; Namespace FStar.UInt8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 8)))
     ;; def=FStar.UInt8.fsti(68,11-68,33); use=FStar.UInt8.fsti(68,11-68,33)
     (= (FStar.UInt8.v (FStar.UInt8.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt8.uint_to_t @x0))
    :qid lemma_FStar.UInt8.vu_inv))
  :named lemma_FStar.UInt8.vu_inv))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_25c72d704900d626b30894312c325451 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.UInt8.fsti(59,21-59,28)
      (= (FStar.UInt8.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_25c72d704900d626b30894312c325451 @x2)))
    :qid refinement_interpretation_Tm_refine_25c72d704900d626b30894312c325451))
  :named refinement_interpretation_Tm_refine_25c72d704900d626b30894312c325451))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
  :named refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name FStar.UInt8.t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(47,8-47,9); use=FStar.UInt8.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt8.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt8.t @u0))
    :qid typing_FStar.UInt8.t))
  :named typing_FStar.UInt8.t))
; free var typing
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,4-57,13); use=FStar.UInt8.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 8)))
     (HasType (FStar.UInt8.uint_to_t @x0) (Tm_refine_25c72d704900d626b30894312c325451 @x0)))
    :pattern ((FStar.UInt8.uint_to_t @x0))
    :qid typing_FStar.UInt8.uint_to_t))
  :named typing_FStar.UInt8.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt8.v; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(51,4-51,5); use=FStar.UInt8.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt8.t Dummy_value))
     (HasType (FStar.UInt8.v @x0) (FStar.UInt.uint_t (BoxInt 8))))
    :pattern ((FStar.UInt8.v @x0))
    :qid typing_FStar.UInt8.v))
  :named typing_FStar.UInt8.v))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6188ec86658c123c2c3404e80bc93cd0 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6188ec86658c123c2c3404e80bc93cd0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6188ec86658c123c2c3404e80bc93cd0)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,35-31,62)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
    :qid refinement_interpretation_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
  :named refinement_interpretation_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
; haseq for Tm_refine_6188ec86658c123c2c3404e80bc93cd0
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6188ec86658c123c2c3404e80bc93cd0))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (FStar.UInt.size (FStar.UInt64.v b) 64 ==>
;       FStar.UInt.size (FStar.UInt64.v b) 64 \/ FStar.UInt.size (FStar.UInt64.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 64 \/ FStar.UInt.size x 8}).
;         return_val == FStar.UInt64.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.UInt.size (FStar.UInt8.v a) 64 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(31,0-31,62); use=FStar.Int.Cast.fst(31,0-31,62)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(31,23-31,62); use=FStar.Int.Cast.fst(31,23-31,62)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(31,35-31,62)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
            (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,44-31,51)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(31,35-31,62)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_6188ec86658c123c2c3404e80bc93cd0)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(31,35-31,62)
              (= @x2 (FStar.UInt64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(31,54-31,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6188ec86658c123c2c3404e80bc93cd0 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6188ec86658c123c2c3404e80bc93cd0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6188ec86658c123c2c3404e80bc93cd0)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,24-32,46)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
    :qid refinement_interpretation_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
  :named refinement_interpretation_Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
; haseq for Tm_refine_6188ec86658c123c2c3404e80bc93cd0
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6188ec86658c123c2c3404e80bc93cd0))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6188ec86658c123c2c3404e80bc93cd0))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v a) 8 ==> FStar.UInt.size (FStar.UInt8.v a) 64) /\
;   (forall (return_val: FStar.UInt.uint_t 64).
;       return_val == FStar.UInt8.v a ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt64.v pure_result = FStar.UInt8.v a ==>
;           FStar.UInt64.uint_to_t (FStar.UInt8.v a) == pure_result ==>
;           FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt8.v a)) = FStar.UInt8.v a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_uint64’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(32,24-32,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,38-32,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,38-32,46)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,38-32,46)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,38-32,46)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(32,38-32,46)
          (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(32,24-32,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(32,24-32,46)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(32,28-32,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(32,28-32,37)
              (= (FStar.UInt64.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(31,35-32,46); use=FStar.Int.Cast.fst(32,24-32,46)
              (= (FStar.UInt64.uint_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(31,44-31,60); use=FStar.Int.Cast.fst(32,24-32,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(31,44-31,60); use=FStar.Int.Cast.fst(32,24-32,46)
              (= (FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_19e88ca5b68046e66eaf6d879a230cb2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_19e88ca5b68046e66eaf6d879a230cb2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_19e88ca5b68046e66eaf6d879a230cb2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,35-34,62)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
    :qid refinement_interpretation_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
  :named refinement_interpretation_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; haseq for Tm_refine_19e88ca5b68046e66eaf6d879a230cb2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (FStar.UInt.size (FStar.UInt32.v b) 32 ==>
;       FStar.UInt.size (FStar.UInt32.v b) 32 \/ FStar.UInt.size (FStar.UInt32.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 32 \/ FStar.UInt.size x 8}).
;         return_val == FStar.UInt32.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.UInt.size (FStar.UInt8.v a) 32 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(34,0-34,62); use=FStar.Int.Cast.fst(34,0-34,62)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(34,23-34,62); use=FStar.Int.Cast.fst(34,23-34,62)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(34,35-34,62)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
             (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,44-34,51)
             (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(34,35-34,62)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_19e88ca5b68046e66eaf6d879a230cb2)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(34,35-34,62)
              (= @x2 (FStar.UInt32.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 32)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(34,54-34,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_19e88ca5b68046e66eaf6d879a230cb2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_19e88ca5b68046e66eaf6d879a230cb2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_19e88ca5b68046e66eaf6d879a230cb2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,24-35,46)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
    :qid refinement_interpretation_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
  :named refinement_interpretation_Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; haseq for Tm_refine_19e88ca5b68046e66eaf6d879a230cb2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_19e88ca5b68046e66eaf6d879a230cb2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_19e88ca5b68046e66eaf6d879a230cb2))
; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v x) 8 ==> FStar.UInt.size (FStar.UInt8.v x) 32) /\
;   (forall (return_val: FStar.UInt.uint_t 32).
;       return_val == FStar.UInt8.v x ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = FStar.UInt8.v x ==>
;           FStar.UInt32.uint_to_t (FStar.UInt8.v x) == pure_result ==>
;           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.UInt8.v x)) = FStar.UInt8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_uint32’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(35,24-35,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,38-35,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,38-35,46)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,38-35,46)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,38-35,46)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(35,38-35,46)
          (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(35,24-35,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(35,24-35,46)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(35,28-35,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(35,28-35,37)
              (= (FStar.UInt32.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(34,35-35,46); use=FStar.Int.Cast.fst(35,24-35,46)
              (= (FStar.UInt32.uint_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(34,44-34,60); use=FStar.Int.Cast.fst(35,24-35,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(34,44-34,60); use=FStar.Int.Cast.fst(35,24-35,46)
              (= (FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt16.t (Dummy_sort) Term)
(declare-fun FStar.UInt16.uint_to_t (Term) Term)
(declare-fun FStar.UInt16.v (Term) Term)
(declare-fun Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt16.t @u0)))
    :pattern ((FStar.UInt16.t @u0))
    :qid constructor_distinct_FStar.UInt16.t))
  :named constructor_distinct_FStar.UInt16.t))
; haseq for Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0))))
    :qid haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; Lemma: FStar.UInt16.uv_inv
;;; Fact-ids: Name FStar.UInt16.uv_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     ;; def=FStar.UInt16.fsti(63,11-63,33); use=FStar.UInt16.fsti(63,11-63,33)
     (= (FStar.UInt16.uint_to_t (FStar.UInt16.v @x0)) @x0))
    :pattern ((FStar.UInt16.v @x0))
    :qid lemma_FStar.UInt16.uv_inv))
  :named lemma_FStar.UInt16.uv_inv))
; Lemma: FStar.UInt16.vu_inv
;;; Fact-ids: Name FStar.UInt16.vu_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     ;; def=FStar.UInt16.fsti(68,11-68,33); use=FStar.UInt16.fsti(68,11-68,33)
     (= (FStar.UInt16.v (FStar.UInt16.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid lemma_FStar.UInt16.vu_inv))
  :named lemma_FStar.UInt16.vu_inv))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.UInt16.fsti(59,21-59,28)
      (= (FStar.UInt16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2)))
    :qid refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; refinement kinding
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; free var typing
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt16.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt16.t @u0))
    :qid typing_FStar.UInt16.t))
  :named typing_FStar.UInt16.t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,4-57,13); use=FStar.UInt16.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     (HasType (FStar.UInt16.uint_to_t @x0) (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid typing_FStar.UInt16.uint_to_t))
  :named typing_FStar.UInt16.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.v; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(51,4-51,5); use=FStar.UInt16.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     (HasType (FStar.UInt16.v @x0) (FStar.UInt.uint_t (BoxInt 16))))
    :pattern ((FStar.UInt16.v @x0))
    :qid typing_FStar.UInt16.v))
  :named typing_FStar.UInt16.v))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
        (FStar.UInt.size @x1 (BoxInt 16)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,35-37,62)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
    :qid refinement_interpretation_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
  :named refinement_interpretation_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; haseq for Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (FStar.UInt.size (FStar.UInt16.v b) 16 ==>
;       FStar.UInt.size (FStar.UInt16.v b) 16 \/ FStar.UInt.size (FStar.UInt16.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 16 \/ FStar.UInt.size x 8}).
;         return_val == FStar.UInt16.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.UInt.size (FStar.UInt8.v a) 16 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(37,0-37,62); use=FStar.Int.Cast.fst(37,0-37,62)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(37,23-37,62); use=FStar.Int.Cast.fst(37,23-37,62)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt16.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(37,35-37,62)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
            (FStar.UInt.size (FStar.UInt16.v @x1) (BoxInt 16)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
             (FStar.UInt.size (FStar.UInt16.v @x1) (BoxInt 16)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,44-37,51)
             (FStar.UInt.size (FStar.UInt16.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(37,35-37,62)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(37,35-37,62)
              (= @x2 (FStar.UInt16.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 16)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(37,54-37,60)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
        (FStar.UInt.size @x1 (BoxInt 16)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,24-38,46)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
    :qid refinement_interpretation_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
  :named refinement_interpretation_Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; haseq for Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4654dd4b2d6f243e5ec6eaf9826069c9))
; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v x) 8 ==> FStar.UInt.size (FStar.UInt8.v x) 16) /\
;   (forall (return_val: FStar.UInt.uint_t 16).
;       return_val == FStar.UInt8.v x ==>
;       (forall (pure_result: FStar.UInt16.t).
;           FStar.UInt16.v pure_result = FStar.UInt8.v x ==>
;           FStar.UInt16.uint_to_t (FStar.UInt8.v x) == pure_result ==>
;           FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.UInt8.v x)) = FStar.UInt8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_uint16’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(38,24-38,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,38-38,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,38-38,46)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,38-38,46)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,38-38,46)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(38,38-38,46)
          (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(38,24-38,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(38,24-38,46)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(38,28-38,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt16.t Dummy_value))
              ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(38,28-38,37)
              (= (FStar.UInt16.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(37,35-38,46); use=FStar.Int.Cast.fst(38,24-38,46)
              (= (FStar.UInt16.uint_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(37,44-37,60); use=FStar.Int.Cast.fst(38,24-38,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(37,44-37,60); use=FStar.Int.Cast.fst(38,24-38,46)
              (= (FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4540dfbe159ce3f577a577d113336bcc () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4540dfbe159ce3f577a577d113336bcc (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4540dfbe159ce3f577a577d113336bcc)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,37-40,65)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4540dfbe159ce3f577a577d113336bcc))
    :qid refinement_interpretation_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
  :named refinement_interpretation_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
; haseq for Tm_refine_4540dfbe159ce3f577a577d113336bcc
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4540dfbe159ce3f577a577d113336bcc))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4540dfbe159ce3f577a577d113336bcc))
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (FStar.UInt.size (FStar.UInt64.v b) 64 ==>
;       FStar.UInt.size (FStar.UInt64.v b) 64 \/ FStar.UInt.size (FStar.UInt64.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 64 \/ FStar.UInt.size x 16}).
;         return_val == FStar.UInt64.v b ==>
;         FStar.UInt.size (FStar.UInt16.v a) 16 ==>
;         FStar.UInt.size (FStar.UInt16.v a) 64 \/ FStar.UInt.size (FStar.UInt16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(40,0-40,65); use=FStar.Int.Cast.fst(40,0-40,65)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(40,24-40,65); use=FStar.Int.Cast.fst(40,24-40,65)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(40,37-40,65)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
            (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,46-40,53)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(40,37-40,65)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_4540dfbe159ce3f577a577d113336bcc)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(40,37-40,65)
              (= @x2 (FStar.UInt64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(40,56-40,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4540dfbe159ce3f577a577d113336bcc () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4540dfbe159ce3f577a577d113336bcc (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4540dfbe159ce3f577a577d113336bcc)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,25-41,48)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4540dfbe159ce3f577a577d113336bcc))
    :qid refinement_interpretation_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
  :named refinement_interpretation_Tm_refine_4540dfbe159ce3f577a577d113336bcc))
; haseq for Tm_refine_4540dfbe159ce3f577a577d113336bcc
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4540dfbe159ce3f577a577d113336bcc))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4540dfbe159ce3f577a577d113336bcc))
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt16.v x) 16 ==> FStar.UInt.size (FStar.UInt16.v x) 64) /\
;   (forall (return_val: FStar.UInt.uint_t 64).
;       return_val == FStar.UInt16.v x ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt64.v pure_result = FStar.UInt16.v x ==>
;           FStar.UInt64.uint_to_t (FStar.UInt16.v x) == pure_result ==>
;           FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt16.v x)) = FStar.UInt16.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_uint64’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(41,25-41,48)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,39-41,48)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,39-41,48)
         (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,39-41,48)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,39-41,48)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(41,39-41,48)
          (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(41,25-41,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(41,25-41,48)
           (= @x1 (FStar.UInt16.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(41,29-41,38)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(41,29-41,38)
              (= (FStar.UInt64.v @x2) (FStar.UInt16.v @x0))
              ;; def=FStar.Int.Cast.fst(40,37-41,48); use=FStar.Int.Cast.fst(41,25-41,48)
              (= (FStar.UInt64.uint_to_t (FStar.UInt16.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(40,46-40,63); use=FStar.Int.Cast.fst(41,25-41,48)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(40,46-40,63); use=FStar.Int.Cast.fst(41,25-41,48)
              (= (FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt16.v @x0))) (FStar.UInt16.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f91ac8d5efb06a83fcdb210426823423 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f91ac8d5efb06a83fcdb210426823423 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f91ac8d5efb06a83fcdb210426823423)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,37-43,65)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f91ac8d5efb06a83fcdb210426823423))
    :qid refinement_interpretation_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
  :named refinement_interpretation_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
; haseq for Tm_refine_f91ac8d5efb06a83fcdb210426823423
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f91ac8d5efb06a83fcdb210426823423))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_f91ac8d5efb06a83fcdb210426823423))
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (FStar.UInt.size (FStar.UInt32.v b) 32 ==>
;       FStar.UInt.size (FStar.UInt32.v b) 32 \/ FStar.UInt.size (FStar.UInt32.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 32 \/ FStar.UInt.size x 16}).
;         return_val == FStar.UInt32.v b ==>
;         FStar.UInt.size (FStar.UInt16.v a) 16 ==>
;         FStar.UInt.size (FStar.UInt16.v a) 32 \/ FStar.UInt.size (FStar.UInt16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(43,0-43,65); use=FStar.Int.Cast.fst(43,0-43,65)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(43,24-43,65); use=FStar.Int.Cast.fst(43,24-43,65)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(43,37-43,65)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
             (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,46-43,53)
             (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(43,37-43,65)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_f91ac8d5efb06a83fcdb210426823423)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(43,37-43,65)
              (= @x2 (FStar.UInt32.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 32)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(43,56-43,63)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f91ac8d5efb06a83fcdb210426823423 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f91ac8d5efb06a83fcdb210426823423 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f91ac8d5efb06a83fcdb210426823423)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,25-44,48)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f91ac8d5efb06a83fcdb210426823423))
    :qid refinement_interpretation_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
  :named refinement_interpretation_Tm_refine_f91ac8d5efb06a83fcdb210426823423))
; haseq for Tm_refine_f91ac8d5efb06a83fcdb210426823423
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f91ac8d5efb06a83fcdb210426823423))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_f91ac8d5efb06a83fcdb210426823423))
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt16.v x) 16 ==> FStar.UInt.size (FStar.UInt16.v x) 32) /\
;   (forall (return_val: FStar.UInt.uint_t 32).
;       return_val == FStar.UInt16.v x ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = FStar.UInt16.v x ==>
;           FStar.UInt32.uint_to_t (FStar.UInt16.v x) == pure_result ==>
;           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.UInt16.v x)) = FStar.UInt16.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_uint32’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(44,25-44,48)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,39-44,48)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,39-44,48)
         (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,39-44,48)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,39-44,48)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(44,39-44,48)
          (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(44,25-44,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(44,25-44,48)
           (= @x1 (FStar.UInt16.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(44,29-44,38)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(44,29-44,38)
              (= (FStar.UInt32.v @x2) (FStar.UInt16.v @x0))
              ;; def=FStar.Int.Cast.fst(43,37-44,48); use=FStar.Int.Cast.fst(44,25-44,48)
              (= (FStar.UInt32.uint_to_t (FStar.UInt16.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(43,46-43,63); use=FStar.Int.Cast.fst(44,25-44,48)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(43,46-43,63); use=FStar.Int.Cast.fst(44,25-44,48)
              (= (FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.UInt16.v @x0))) (FStar.UInt16.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(46,0-46,72); use=FStar.Int.Cast.fst(46,0-46,72)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(46,24-46,72); use=FStar.Int.Cast.fst(46,24-46,72)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(46,64-46,70)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(46,64-46,70)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(46,64-46,70)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt16.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.UInt16.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.UInt16.v x % Prims.pow2 8 ==>
;               FStar.UInt16.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.UInt16.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.UInt16.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.UInt16.v x % Prims.pow2 8)) =
;                   FStar.UInt16.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_uint8’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(47,24-47,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(47,48-47,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(47,48-47,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(47,48-47,54)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(47,24-47,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(47,24-47,55)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(47,24-47,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(47,27-47,55)
              (= (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(47,24-47,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(47,37-47,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(47,37-47,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(47,37-47,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(47,24-47,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(47,24-47,55)
                  (= @x3 (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(47,24-47,55)
                  (= (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(47,27-47,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(47,27-47,36)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(46,37-47,55); use=FStar.Int.Cast.fst(47,24-47,55)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(46,45-46,70); use=FStar.Int.Cast.fst(47,24-47,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(46,45-46,70); use=FStar.Int.Cast.fst(47,24-47,55)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint16_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,37-49,65)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
    :qid refinement_interpretation_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
  :named refinement_interpretation_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; haseq for Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (FStar.UInt.size (FStar.UInt64.v b) 64 ==>
;       FStar.UInt.size (FStar.UInt64.v b) 64 \/ FStar.UInt.size (FStar.UInt64.v b) 32) /\
;     (forall (return_val: x: Prims.int{FStar.UInt.size x 64 \/ FStar.UInt.size x 32}).
;         return_val == FStar.UInt64.v b ==>
;         FStar.UInt.size (FStar.UInt32.v a) 32 ==>
;         FStar.UInt.size (FStar.UInt32.v a) 64 \/ FStar.UInt.size (FStar.UInt32.v a) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(49,0-49,65); use=FStar.Int.Cast.fst(49,0-49,65)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(49,24-49,65); use=FStar.Int.Cast.fst(49,24-49,65)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(49,37-49,65)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
            (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
           (or
            label_1
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,46-49,53)
             (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(49,37-49,65)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(49,37-49,65)
              (= @x2 (FStar.UInt64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(49,56-49,63)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
        (FStar.UInt.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,25-50,48)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
    :qid refinement_interpretation_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
  :named refinement_interpretation_Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; haseq for Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a16f87d3d33f1a5fd74bee8c48ea5bbe))
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt32.v x) 32 ==> FStar.UInt.size (FStar.UInt32.v x) 64) /\
;   (forall (return_val: FStar.UInt.uint_t 64).
;       return_val == FStar.UInt32.v x ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt64.v pure_result = FStar.UInt32.v x ==>
;           FStar.UInt64.uint_to_t (FStar.UInt32.v x) == pure_result ==>
;           FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt32.v x)) = FStar.UInt32.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_uint64’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(50,25-50,48)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,39-50,48)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,39-50,48)
         (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,39-50,48)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,39-50,48)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(50,39-50,48)
          (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(50,25-50,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(50,25-50,48)
           (= @x1 (FStar.UInt32.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(50,29-50,38)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(50,29-50,38)
              (= (FStar.UInt64.v @x2) (FStar.UInt32.v @x0))
              ;; def=FStar.Int.Cast.fst(49,37-50,48); use=FStar.Int.Cast.fst(50,25-50,48)
              (= (FStar.UInt64.uint_to_t (FStar.UInt32.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(49,46-49,63); use=FStar.Int.Cast.fst(50,25-50,48)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(49,46-49,63); use=FStar.Int.Cast.fst(50,25-50,48)
              (= (FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.UInt32.v @x0))) (FStar.UInt32.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(52,0-52,75); use=FStar.Int.Cast.fst(52,0-52,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(52,24-52,75); use=FStar.Int.Cast.fst(52,24-52,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(52,66-52,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(52,66-52,73)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(52,66-52,73)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt32.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.UInt32.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.UInt32.v x % Prims.pow2 16 ==>
;               FStar.UInt32.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.UInt32.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.UInt32.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.UInt32.v x % Prims.pow2 16)) =
;                   FStar.UInt32.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_uint16’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(53,25-53,58)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(53,50-53,57)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(53,50-53,57)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(53,50-53,57)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(53,25-53,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(53,25-53,58)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(53,25-53,58)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(53,29-53,58)
              (= (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(53,25-53,58)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(53,39-53,58)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(53,39-53,58)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(53,39-53,58)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(53,25-53,58)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(53,25-53,58)
                  (= @x3 (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(53,25-53,58)
                  (= (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(53,29-53,38)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(53,29-53,38)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(52,37-53,58); use=FStar.Int.Cast.fst(53,25-53,58)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(52,46-52,73); use=FStar.Int.Cast.fst(53,25-53,58)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(52,46-52,73); use=FStar.Int.Cast.fst(53,25-53,58)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint32_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(55,0-55,72); use=FStar.Int.Cast.fst(55,0-55,72)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(55,24-55,72); use=FStar.Int.Cast.fst(55,24-55,72)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(55,64-55,70)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(55,64-55,70)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(55,64-55,70)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt32.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.UInt32.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.UInt32.v x % Prims.pow2 8 ==>
;               FStar.UInt32.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.UInt32.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.UInt32.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.UInt32.v x % Prims.pow2 8)) =
;                   FStar.UInt32.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_uint8’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(56,24-56,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(56,48-56,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(56,48-56,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(56,48-56,54)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(56,24-56,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(56,24-56,55)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(56,24-56,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(56,27-56,55)
              (= (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(56,24-56,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(56,37-56,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(56,37-56,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(56,37-56,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(56,24-56,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(56,24-56,55)
                  (= @x3 (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(56,24-56,55)
                  (= (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(56,27-56,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(56,27-56,36)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(55,37-56,55); use=FStar.Int.Cast.fst(56,24-56,55)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(55,45-55,70); use=FStar.Int.Cast.fst(56,24-56,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(55,45-55,70); use=FStar.Int.Cast.fst(56,24-56,55)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint32_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(58,0-58,75); use=FStar.Int.Cast.fst(58,0-58,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(58,24-58,75); use=FStar.Int.Cast.fst(58,24-58,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(58,66-58,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(58,66-58,73)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(58,66-58,73)
          (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x % Prims.pow2 32 == any_result ==>
;           FStar.UInt.size (FStar.UInt64.v x % Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.UInt.uint_t 32).
;               return_val == FStar.UInt64.v x % Prims.pow2 32 ==>
;               FStar.UInt64.v x % Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = FStar.UInt64.v x % Prims.pow2 32 ==>
;                   FStar.UInt32.uint_to_t (FStar.UInt64.v x % Prims.pow2 32) == pure_result ==>
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.UInt64.v x % Prims.pow2 32)) =
;                   FStar.UInt64.v x % Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_uint32’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(59,25-59,58)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(59,50-59,57)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(59,50-59,57)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(59,50-59,57)
         (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(59,25-59,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(59,25-59,58)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(59,25-59,58)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Int.Cast.fst(59,29-59,58)
              (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(59,25-59,58)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(59,39-59,58)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(59,39-59,58)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(59,39-59,58)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(59,25-59,58)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(59,25-59,58)
                  (= @x3 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Int.Cast.fst(59,25-59,58)
                  (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(59,29-59,38)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(59,29-59,38)
                     (=
                      (FStar.UInt32.v @x4)
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(58,37-59,58); use=FStar.Int.Cast.fst(59,25-59,58)
                     (=
                      (FStar.UInt32.uint_to_t
                       (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(58,46-58,73); use=FStar.Int.Cast.fst(59,25-59,58)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(58,46-58,73); use=FStar.Int.Cast.fst(59,25-59,58)
                     (=
                      (FStar.UInt32.v
                       (FStar.UInt32.uint_to_t
                        (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint64_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(61,0-61,75); use=FStar.Int.Cast.fst(61,0-61,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(61,24-61,75); use=FStar.Int.Cast.fst(61,24-61,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(61,66-61,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(61,66-61,73)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(61,66-61,73)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.UInt64.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.UInt64.v x % Prims.pow2 16 ==>
;               FStar.UInt64.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.UInt64.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.UInt64.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.UInt64.v x % Prims.pow2 16)) =
;                   FStar.UInt64.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_uint16’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(62,25-62,58)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(62,50-62,57)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(62,50-62,57)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(62,50-62,57)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(62,25-62,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(62,25-62,58)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(62,25-62,58)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(62,29-62,58)
              (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(62,25-62,58)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(62,39-62,58)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(62,39-62,58)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(62,39-62,58)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(62,25-62,58)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(62,25-62,58)
                  (= @x3 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(62,25-62,58)
                  (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(62,29-62,38)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(62,29-62,38)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(61,37-62,58); use=FStar.Int.Cast.fst(62,25-62,58)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(61,46-61,73); use=FStar.Int.Cast.fst(62,25-62,58)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(61,46-61,73); use=FStar.Int.Cast.fst(62,25-62,58)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint64_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(64,0-64,72); use=FStar.Int.Cast.fst(64,0-64,72)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(64,24-64,72); use=FStar.Int.Cast.fst(64,24-64,72)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(64,64-64,70)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(64,64-64,70)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(64,64-64,70)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.UInt64.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.UInt64.v x % Prims.pow2 8 ==>
;               FStar.UInt64.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.UInt64.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.UInt64.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.UInt64.v x % Prims.pow2 8)) =
;                   FStar.UInt64.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_uint8’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(65,24-65,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(65,48-65,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(65,48-65,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(65,48-65,54)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(65,24-65,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(65,24-65,55)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(65,24-65,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(65,27-65,55)
              (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(65,24-65,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(65,37-65,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(65,37-65,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(65,37-65,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(65,24-65,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(65,24-65,55)
                  (= @x3 (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(65,24-65,55)
                  (= (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(65,27-65,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(65,27-65,36)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(64,37-65,55); use=FStar.Int.Cast.fst(65,24-65,55)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(64,45-64,70); use=FStar.Int.Cast.fst(65,24-65,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(64,45-64,70); use=FStar.Int.Cast.fst(65,24-65,55)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.uint64_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
(declare-fun FStar.Int64.int_to_t (Term) Term)
(declare-fun FStar.Int64.t (Dummy_sort) Term)
(declare-fun FStar.Int64.v (Term) Term)
(declare-fun FStar.Int8.int_to_t (Term) Term)
(declare-fun FStar.Int8.t (Dummy_sort) Term)
(declare-fun FStar.Int8.v (Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Tm_refine_20b9727bfb368ca1ad6e64242df43812 (Term) Term)
(declare-fun Tm_refine_627483b23b11d5a071fe1ff3a43454b1 (Term) Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int64.t @u0)))
    :pattern ((FStar.Int64.t @u0))
    :qid constructor_distinct_FStar.Int64.t))
  :named constructor_distinct_FStar.Int64.t))
; Constructor distinct
;;; Fact-ids: Name FStar.Int8.t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(27,8-27,9); use=FStar.Int8.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int8.t @u0)))
    :pattern ((FStar.Int8.t @u0))
    :qid constructor_distinct_FStar.Int8.t))
  :named constructor_distinct_FStar.Int8.t))
; Equation for FStar.Int.fits
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.Int.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.Int.max_int @x1))))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid equation_FStar.Int.fits))
  :named equation_FStar.Int.fits))
; Equation for FStar.Int.int_t
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.Int.int_t @x0) (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))
    :pattern ((FStar.Int.int_t @x0))
    :qid equation_FStar.Int.int_t))
  :named equation_FStar.Int.int_t))
; Equation for FStar.Int.max_int
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.max_int @x0)
     (Prims.op_Subtraction (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 1)))
    :pattern ((FStar.Int.max_int @x0))
    :qid equation_FStar.Int.max_int))
  :named equation_FStar.Int.max_int))
; Equation for FStar.Int.min_int
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (= (FStar.Int.min_int @x0) (Prims.op_Minus (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
    :pattern ((FStar.Int.min_int @x0))
    :qid equation_FStar.Int.min_int))
  :named equation_FStar.Int.min_int))
; Equation for FStar.Int.size
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.size @x0 @x1) (Prims.b2t (FStar.Int.fits @x0 @x1)))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid equation_FStar.Int.size))
  :named equation_FStar.Int.size))
; haseq for Tm_refine_20b9727bfb368ca1ad6e64242df43812
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0))))
    :qid haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
; haseq for Tm_refine_627483b23b11d5a071fe1ff3a43454b1
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0))))
    :qid haseqTm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named haseqTm_refine_627483b23b11d5a071fe1ff3a43454b1))
; haseq for Tm_refine_c156ecc6eab05d1687a383ef171435eb
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))))
    :qid haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
; Lemma: FStar.Int64.uv_inv
;;; Fact-ids: Name FStar.Int64.uv_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     ;; def=FStar.Int64.fsti(38,11-38,32); use=FStar.Int64.fsti(38,11-38,32)
     (= (FStar.Int64.int_to_t (FStar.Int64.v @x0)) @x0))
    :pattern ((FStar.Int64.v @x0))
    :qid lemma_FStar.Int64.uv_inv))
  :named lemma_FStar.Int64.uv_inv))
; Lemma: FStar.Int64.vu_inv
;;; Fact-ids: Name FStar.Int64.vu_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     ;; def=FStar.Int64.fsti(42,11-42,32); use=FStar.Int64.fsti(42,11-42,32)
     (= (FStar.Int64.v (FStar.Int64.int_to_t @x0)) @x0))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid lemma_FStar.Int64.vu_inv))
  :named lemma_FStar.Int64.vu_inv))
; Lemma: FStar.Int8.uv_inv
;;; Fact-ids: Name FStar.Int8.uv_inv; Namespace FStar.Int8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int8.t Dummy_value))
     ;; def=FStar.Int8.fsti(38,11-38,32); use=FStar.Int8.fsti(38,11-38,32)
     (= (FStar.Int8.int_to_t (FStar.Int8.v @x0)) @x0))
    :pattern ((FStar.Int8.v @x0))
    :qid lemma_FStar.Int8.uv_inv))
  :named lemma_FStar.Int8.uv_inv))
; Lemma: FStar.Int8.vu_inv
;;; Fact-ids: Name FStar.Int8.vu_inv; Namespace FStar.Int8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 8)))
     ;; def=FStar.Int8.fsti(42,11-42,32); use=FStar.Int8.fsti(42,11-42,32)
     (= (FStar.Int8.v (FStar.Int8.int_to_t @x0)) @x0))
    :pattern ((FStar.Int8.int_to_t @x0))
    :qid lemma_FStar.Int8.vu_inv))
  :named lemma_FStar.Int8.vu_inv))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int64.fsti(35,21-35,28)
      (= (FStar.Int64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2)))
    :qid refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int8.fsti(35,21-35,28)
      (= (FStar.Int8.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x2)))
    :qid refinement_interpretation_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named refinement_interpretation_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
      (Valid
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
       (FStar.Int.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2)))
    :qid refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement kinding
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named refinement_kinding_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
; refinement kinding
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; free var typing
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid typing_FStar.Int.fits))
  :named typing_FStar.Int.fits))
; free var typing
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Int.int_t @x0))
    :qid typing_FStar.Int.int_t))
  :named typing_FStar.Int.int_t))
; free var typing
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.max_int @x0) Prims.int))
    :pattern ((FStar.Int.max_int @x0))
    :qid typing_FStar.Int.max_int))
  :named typing_FStar.Int.max_int))
; free var typing
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.min_int @x0) Prims.int))
    :pattern ((FStar.Int.min_int @x0))
    :qid typing_FStar.Int.min_int))
  :named typing_FStar.Int.min_int))
; free var typing
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.size @x0 @x1) Prims.prop))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid typing_FStar.Int.size))
  :named typing_FStar.Int.size))
; free var typing
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,4-33,12); use=FStar.Int64.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     (HasType (FStar.Int64.int_to_t @x0) (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid typing_FStar.Int64.int_to_t))
  :named typing_FStar.Int64.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int64.t @u0) Prims.eqtype)
    :pattern ((FStar.Int64.t @u0))
    :qid typing_FStar.Int64.t))
  :named typing_FStar.Int64.t))
; free var typing
;;; Fact-ids: Name FStar.Int64.v; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(29,4-29,5); use=FStar.Int64.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     (HasType (FStar.Int64.v @x0) (FStar.Int.int_t (BoxInt 64))))
    :pattern ((FStar.Int64.v @x0))
    :qid typing_FStar.Int64.v))
  :named typing_FStar.Int64.v))
; free var typing
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,4-33,12); use=FStar.Int8.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 8)))
     (HasType (FStar.Int8.int_to_t @x0) (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0)))
    :pattern ((FStar.Int8.int_to_t @x0))
    :qid typing_FStar.Int8.int_to_t))
  :named typing_FStar.Int8.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int8.t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(27,8-27,9); use=FStar.Int8.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int8.t @u0) Prims.eqtype)
    :pattern ((FStar.Int8.t @u0))
    :qid typing_FStar.Int8.t))
  :named typing_FStar.Int8.t))
; free var typing
;;; Fact-ids: Name FStar.Int8.v; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(29,4-29,5); use=FStar.Int8.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int8.t Dummy_value))
     (HasType (FStar.Int8.v @x0) (FStar.Int.int_t (BoxInt 8))))
    :pattern ((FStar.Int8.v @x0))
    :qid typing_FStar.Int8.v))
  :named typing_FStar.Int8.v))
; free var typing
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,33-69,60)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
    :qid refinement_interpretation_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
  :named refinement_interpretation_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; haseq for Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.Int.size (FStar.Int64.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.Int.size x 8}).
;         return_val == FStar.Int64.v b ==>
;         FStar.Int.size (FStar.Int8.v a) 8 ==>
;         FStar.Int.size (FStar.Int8.v a) 64 \/ FStar.Int.size (FStar.Int8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_int64’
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
   ;; def=FStar.Int.Cast.fst(69,0-69,60); use=FStar.Int.Cast.fst(69,0-69,60)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(69,21-69,60); use=FStar.Int.Cast.fst(69,21-69,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(69,33-69,60)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,42-69,49)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(69,33-69,60)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(69,33-69,60)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 64)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(69,52-69,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,22-70,43)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
    :qid refinement_interpretation_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
  :named refinement_interpretation_Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; haseq for Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a399bc5b4c3acf4a57becd3ec8db4b3b))
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (FStar.Int.size (FStar.Int8.v x) 8 ==> FStar.Int.size (FStar.Int8.v x) 64) /\
;   (forall (return_val: FStar.Int.int_t 64).
;       return_val == FStar.Int8.v x ==>
;       (forall (pure_result: FStar.Int64.t).
;           FStar.Int64.v pure_result = FStar.Int8.v x ==>
;           FStar.Int64.int_to_t (FStar.Int8.v x) == pure_result ==>
;           FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int8.v x)) = FStar.Int8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_int64’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(70,22-70,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(70,22-70,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(70,22-70,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(70,26-70,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(70,26-70,34)
              (= (FStar.Int64.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(69,33-70,43); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(70,22-70,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(70,22-70,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(70,22-70,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(70,26-70,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(70,26-70,34)
              (= (FStar.Int64.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(69,33-70,43); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(70,22-70,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(70,22-70,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(70,22-70,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(70,26-70,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(70,26-70,34)
              (= (FStar.Int64.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(69,33-70,43); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(70,22-70,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(70,35-70,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(70,22-70,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(70,22-70,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(70,26-70,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(70,26-70,34)
              (= (FStar.Int64.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(69,33-70,43); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(69,42-69,58); use=FStar.Int.Cast.fst(70,22-70,43)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int32.int_to_t (Term) Term)
(declare-fun FStar.Int32.t (Dummy_sort) Term)
(declare-fun FStar.Int32.v (Term) Term)
(declare-fun Tm_refine_627e9f1cc724efa294bbc10092665eb4 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Int32.t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(27,8-27,9); use=FStar.Int32.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int32.t @u0)))
    :pattern ((FStar.Int32.t @u0))
    :qid constructor_distinct_FStar.Int32.t))
  :named constructor_distinct_FStar.Int32.t))
; haseq for Tm_refine_627e9f1cc724efa294bbc10092665eb4
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0))))
    :qid haseqTm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named haseqTm_refine_627e9f1cc724efa294bbc10092665eb4))
; Lemma: FStar.Int32.uv_inv
;;; Fact-ids: Name FStar.Int32.uv_inv; Namespace FStar.Int32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int32.t Dummy_value))
     ;; def=FStar.Int32.fsti(38,11-38,32); use=FStar.Int32.fsti(38,11-38,32)
     (= (FStar.Int32.int_to_t (FStar.Int32.v @x0)) @x0))
    :pattern ((FStar.Int32.v @x0))
    :qid lemma_FStar.Int32.uv_inv))
  :named lemma_FStar.Int32.uv_inv))
; Lemma: FStar.Int32.vu_inv
;;; Fact-ids: Name FStar.Int32.vu_inv; Namespace FStar.Int32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 32)))
     ;; def=FStar.Int32.fsti(42,11-42,32); use=FStar.Int32.fsti(42,11-42,32)
     (= (FStar.Int32.v (FStar.Int32.int_to_t @x0)) @x0))
    :pattern ((FStar.Int32.int_to_t @x0))
    :qid lemma_FStar.Int32.vu_inv))
  :named lemma_FStar.Int32.vu_inv))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int32.fsti(35,21-35,28)
      (= (FStar.Int32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x2)))
    :qid refinement_interpretation_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named refinement_interpretation_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
; refinement kinding
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named refinement_kinding_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
; free var typing
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,4-33,12); use=FStar.Int32.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 32)))
     (HasType (FStar.Int32.int_to_t @x0) (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0)))
    :pattern ((FStar.Int32.int_to_t @x0))
    :qid typing_FStar.Int32.int_to_t))
  :named typing_FStar.Int32.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int32.t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(27,8-27,9); use=FStar.Int32.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int32.t @u0) Prims.eqtype)
    :pattern ((FStar.Int32.t @u0))
    :qid typing_FStar.Int32.t))
  :named typing_FStar.Int32.t))
; free var typing
;;; Fact-ids: Name FStar.Int32.v; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(29,4-29,5); use=FStar.Int32.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int32.t Dummy_value))
     (HasType (FStar.Int32.v @x0) (FStar.Int.int_t (BoxInt 32))))
    :pattern ((FStar.Int32.v @x0))
    :qid typing_FStar.Int32.v))
  :named typing_FStar.Int32.v))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_20555d4690db1ab7ba8f509bea00b24d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_20555d4690db1ab7ba8f509bea00b24d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_20555d4690db1ab7ba8f509bea00b24d)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,33-72,60)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
    :qid refinement_interpretation_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
  :named refinement_interpretation_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
; haseq for Tm_refine_20555d4690db1ab7ba8f509bea00b24d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_20555d4690db1ab7ba8f509bea00b24d))
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (FStar.Int.size (FStar.Int32.v b) 32 ==>
;       FStar.Int.size (FStar.Int32.v b) 32 \/ FStar.Int.size (FStar.Int32.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 32 \/ FStar.Int.size x 8}).
;         return_val == FStar.Int32.v b ==>
;         FStar.Int.size (FStar.Int8.v a) 8 ==>
;         FStar.Int.size (FStar.Int8.v a) 32 \/ FStar.Int.size (FStar.Int8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_int32’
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
   ;; def=FStar.Int.Cast.fst(72,0-72,60); use=FStar.Int.Cast.fst(72,0-72,60)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(72,21-72,60); use=FStar.Int.Cast.fst(72,21-72,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(72,33-72,60)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
            (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,42-72,49)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(72,33-72,60)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_20555d4690db1ab7ba8f509bea00b24d)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(72,33-72,60)
              (= @x2 (FStar.Int32.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 32)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(72,52-72,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_20555d4690db1ab7ba8f509bea00b24d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_20555d4690db1ab7ba8f509bea00b24d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_20555d4690db1ab7ba8f509bea00b24d)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,22-73,43)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
    :qid refinement_interpretation_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
  :named refinement_interpretation_Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
; haseq for Tm_refine_20555d4690db1ab7ba8f509bea00b24d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_20555d4690db1ab7ba8f509bea00b24d))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_20555d4690db1ab7ba8f509bea00b24d))
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (FStar.Int.size (FStar.Int8.v x) 8 ==> FStar.Int.size (FStar.Int8.v x) 32) /\
;   (forall (return_val: FStar.Int.int_t 32).
;       return_val == FStar.Int8.v x ==>
;       (forall (pure_result: FStar.Int32.t).
;           FStar.Int32.v pure_result = FStar.Int8.v x ==>
;           FStar.Int32.int_to_t (FStar.Int8.v x) == pure_result ==>
;           FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int8.v x)) = FStar.Int8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_int32’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(73,22-73,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(73,22-73,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(73,22-73,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(73,26-73,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(73,26-73,34)
              (= (FStar.Int32.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(72,33-73,43); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(73,22-73,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(73,22-73,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(73,22-73,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(73,26-73,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(73,26-73,34)
              (= (FStar.Int32.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(72,33-73,43); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(73,22-73,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(73,22-73,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(73,22-73,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(73,26-73,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(73,26-73,34)
              (= (FStar.Int32.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(72,33-73,43); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(73,22-73,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(73,35-73,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(73,22-73,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(73,22-73,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(73,26-73,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(73,26-73,34)
              (= (FStar.Int32.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(72,33-73,43); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(72,42-72,58); use=FStar.Int.Cast.fst(73,22-73,43)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int16.int_to_t (Term) Term)
(declare-fun FStar.Int16.t (Dummy_sort) Term)
(declare-fun FStar.Int16.v (Term) Term)
(declare-fun Tm_refine_3d5525dd50da96925771e0566aa2cb99 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int16.t @u0)))
    :pattern ((FStar.Int16.t @u0))
    :qid constructor_distinct_FStar.Int16.t))
  :named constructor_distinct_FStar.Int16.t))
; haseq for Tm_refine_3d5525dd50da96925771e0566aa2cb99
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0))))
    :qid haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
; Lemma: FStar.Int16.uv_inv
;;; Fact-ids: Name FStar.Int16.uv_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     ;; def=FStar.Int16.fsti(38,11-38,32); use=FStar.Int16.fsti(38,11-38,32)
     (= (FStar.Int16.int_to_t (FStar.Int16.v @x0)) @x0))
    :pattern ((FStar.Int16.v @x0))
    :qid lemma_FStar.Int16.uv_inv))
  :named lemma_FStar.Int16.uv_inv))
; Lemma: FStar.Int16.vu_inv
;;; Fact-ids: Name FStar.Int16.vu_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     ;; def=FStar.Int16.fsti(42,11-42,32); use=FStar.Int16.fsti(42,11-42,32)
     (= (FStar.Int16.v (FStar.Int16.int_to_t @x0)) @x0))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid lemma_FStar.Int16.vu_inv))
  :named lemma_FStar.Int16.vu_inv))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int16.fsti(35,21-35,28)
      (= (FStar.Int16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2)))
    :qid refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; refinement kinding
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; free var typing
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,4-33,12); use=FStar.Int16.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     (HasType (FStar.Int16.int_to_t @x0) (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid typing_FStar.Int16.int_to_t))
  :named typing_FStar.Int16.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int16.t @u0) Prims.eqtype)
    :pattern ((FStar.Int16.t @u0))
    :qid typing_FStar.Int16.t))
  :named typing_FStar.Int16.t))
; free var typing
;;; Fact-ids: Name FStar.Int16.v; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(29,4-29,5); use=FStar.Int16.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     (HasType (FStar.Int16.v @x0) (FStar.Int.int_t (BoxInt 16))))
    :pattern ((FStar.Int16.v @x0))
    :qid typing_FStar.Int16.v))
  :named typing_FStar.Int16.v))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b44e12994d2f4788a60cf11dcbfb8611 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b44e12994d2f4788a60cf11dcbfb8611 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b44e12994d2f4788a60cf11dcbfb8611)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
        (FStar.Int.size @x1 (BoxInt 16)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,33-75,60)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
    :qid refinement_interpretation_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
  :named refinement_interpretation_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; haseq for Tm_refine_b44e12994d2f4788a60cf11dcbfb8611
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (FStar.Int.size (FStar.Int16.v b) 16 ==>
;       FStar.Int.size (FStar.Int16.v b) 16 \/ FStar.Int.size (FStar.Int16.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 16 \/ FStar.Int.size x 8}).
;         return_val == FStar.Int16.v b ==>
;         FStar.Int.size (FStar.Int8.v a) 8 ==>
;         FStar.Int.size (FStar.Int8.v a) 16 \/ FStar.Int.size (FStar.Int8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_int16’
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
   ;; def=FStar.Int.Cast.fst(75,0-75,60); use=FStar.Int.Cast.fst(75,0-75,60)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(75,21-75,60); use=FStar.Int.Cast.fst(75,21-75,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int16.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(75,33-75,60)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
            (FStar.Int.size (FStar.Int16.v @x1) (BoxInt 16)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
             (FStar.Int.size (FStar.Int16.v @x1) (BoxInt 16)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,42-75,49)
             (FStar.Int.size (FStar.Int16.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(75,33-75,60)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_b44e12994d2f4788a60cf11dcbfb8611)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(75,33-75,60)
              (= @x2 (FStar.Int16.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 16)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(75,52-75,58)
               (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b44e12994d2f4788a60cf11dcbfb8611 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b44e12994d2f4788a60cf11dcbfb8611 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b44e12994d2f4788a60cf11dcbfb8611)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
        (FStar.Int.size @x1 (BoxInt 16)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,22-76,43)
        (FStar.Int.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
    :qid refinement_interpretation_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
  :named refinement_interpretation_Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; haseq for Tm_refine_b44e12994d2f4788a60cf11dcbfb8611
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b44e12994d2f4788a60cf11dcbfb8611))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b44e12994d2f4788a60cf11dcbfb8611))
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (FStar.Int.size (FStar.Int8.v x) 8 ==> FStar.Int.size (FStar.Int8.v x) 16) /\
;   (forall (return_val: FStar.Int.int_t 16).
;       return_val == FStar.Int8.v x ==>
;       (forall (pure_result: FStar.Int16.t).
;           FStar.Int16.v pure_result = FStar.Int8.v x ==>
;           FStar.Int16.int_to_t (FStar.Int8.v x) == pure_result ==>
;           FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int8.v x)) = FStar.Int8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_int16’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(76,22-76,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(76,22-76,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(76,22-76,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(76,26-76,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(76,26-76,34)
              (= (FStar.Int16.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(75,33-76,43); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(76,22-76,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(76,22-76,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(76,22-76,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(76,26-76,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(76,26-76,34)
              (= (FStar.Int16.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(75,33-76,43); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(76,22-76,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(76,22-76,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(76,22-76,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(76,26-76,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(76,26-76,34)
              (= (FStar.Int16.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(75,33-76,43); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(76,22-76,43)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (Valid
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(76,35-76,43)
          (FStar.Int.size (FStar.Int8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(76,22-76,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(76,22-76,43)
           (= @x1 (FStar.Int8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(76,26-76,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(76,26-76,34)
              (= (FStar.Int16.v @x2) (FStar.Int8.v @x0))
              ;; def=FStar.Int.Cast.fst(75,33-76,43); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.int_to_t (FStar.Int8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(75,42-75,58); use=FStar.Int.Cast.fst(76,22-76,43)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int8.v @x0))) (FStar.Int8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,35-78,63)
        (FStar.Int.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
    :qid refinement_interpretation_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
  :named refinement_interpretation_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; haseq for Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.Int.size (FStar.Int64.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.Int.size x 16}).
;         return_val == FStar.Int64.v b ==>
;         FStar.Int.size (FStar.Int16.v a) 16 ==>
;         FStar.Int.size (FStar.Int16.v a) 64 \/ FStar.Int.size (FStar.Int16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_int64’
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
   ;; def=FStar.Int.Cast.fst(78,0-78,63); use=FStar.Int.Cast.fst(78,0-78,63)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(78,22-78,63); use=FStar.Int.Cast.fst(78,22-78,63)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(78,35-78,63)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,44-78,51)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(78,35-78,63)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(78,35-78,63)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 16))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 64)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(78,54-78,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.Cast.op_At_Percent (Term Term) Term)
(declare-fun FStar.Int.op_At_Percent (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_6f861454c283cab7fef581bd2f2d57c5 () Term)
; Equation for FStar.Int.Cast.op_At_Percent
;;; Fact-ids: Name FStar.Int.Cast.op_At_Percent; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(27,4-27,17); use=FStar.Int.Cast.fst(27,4-27,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.Cast.op_At_Percent @x0 @x1) (FStar.Int.op_At_Percent @x0 @x1))
    :pattern ((FStar.Int.Cast.op_At_Percent @x0 @x1))
    :qid equation_FStar.Int.Cast.op_At_Percent))
  :named equation_FStar.Int.Cast.op_At_Percent))
; Equation for FStar.Int.op_At_Percent
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_At_Percent @x0 @x1)
     (let
       ((@lb2
         (Prims.op_GreaterThanOrEqual (Prims.op_Modulus @x0 @x1) (Prims.op_Division @x1 (BoxInt 2)))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Subtraction (Prims.op_Modulus @x0 @x1) @x1)
       (Prims.op_Modulus @x0 @x1))))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid equation_FStar.Int.op_At_Percent))
  :named equation_FStar.Int.op_At_Percent))
; haseq for Tm_refine_6f861454c283cab7fef581bd2f2d57c5
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6f861454c283cab7fef581bd2f2d57c5))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,26-57,46); use=FStar.Int.fsti(57,26-57,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(57,33-57,36)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(57,39-57,44)
      (= (Prims.op_Modulus @x1 (BoxInt 2)) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
    :qid refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
  :named refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; refinement kinding
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (HasType Tm_refine_6f861454c283cab7fef581bd2f2d57c5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; free var typing
;;; Fact-ids: Name FStar.Int.Cast.op_At_Percent; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(27,4-27,17); use=FStar.Int.Cast.fst(27,4-27,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
     (HasType (FStar.Int.Cast.op_At_Percent @x0 @x1) Prims.int))
    :pattern ((FStar.Int.Cast.op_At_Percent @x0 @x1))
    :qid typing_FStar.Int.Cast.op_At_Percent))
  :named typing_FStar.Int.Cast.op_At_Percent))
; free var typing
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
     (HasType (FStar.Int.op_At_Percent @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid typing_FStar.Int.op_At_Percent))
  :named typing_FStar.Int.op_At_Percent))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,23-79,56)
        (FStar.Int.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
    :qid refinement_interpretation_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
  :named refinement_interpretation_Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; haseq for Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_d4a84b93f9d98f1d1f86f8d8c79db285))
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 > 0 /\ Prims.pow2 64 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x @% Prims.pow2 64 == any_result ==>
;           FStar.Int.size (FStar.Int16.v x @% Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.Int.int_t 64).
;               return_val == FStar.Int16.v x @% Prims.pow2 64 ==>
;               FStar.Int16.v x @% Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.Int64.t).
;                   FStar.Int64.v pure_result = FStar.Int16.v x @% Prims.pow2 64 ==>
;                   FStar.Int64.int_to_t (FStar.Int16.v x @% Prims.pow2 64) == pure_result ==>
;                   FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int16.v x @% Prims.pow2 64)) =
;                   FStar.Int16.v x))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_int64’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(79,48-79,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(79,23-79,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(79,27-79,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(79,27-79,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(79,27-79,35)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(78,35-79,56); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(79,48-79,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(79,23-79,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(79,27-79,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(79,27-79,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(79,27-79,35)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(78,35-79,56); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(79,48-79,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(79,23-79,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(79,27-79,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(79,27-79,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(79,27-79,35)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(78,35-79,56); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int64, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(79,48-79,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(79,48-79,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(79,48-79,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(79,23-79,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(79,27-79,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(79,23-79,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(79,36-79,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(79,23-79,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(79,23-79,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(79,27-79,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(79,27-79,35)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(78,35-79,56); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(78,44-78,61); use=FStar.Int.Cast.fst(79,23-79,56)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,35-81,63)
        (FStar.Int.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
    :qid refinement_interpretation_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
  :named refinement_interpretation_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; haseq for Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (FStar.Int.size (FStar.Int32.v b) 32 ==>
;       FStar.Int.size (FStar.Int32.v b) 32 \/ FStar.Int.size (FStar.Int32.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 32 \/ FStar.Int.size x 16}).
;         return_val == FStar.Int32.v b ==>
;         FStar.Int.size (FStar.Int16.v a) 16 ==>
;         FStar.Int.size (FStar.Int16.v a) 32 \/ FStar.Int.size (FStar.Int16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_int32’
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
   ;; def=FStar.Int.Cast.fst(81,0-81,63); use=FStar.Int.Cast.fst(81,0-81,63)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(81,22-81,63); use=FStar.Int.Cast.fst(81,22-81,63)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(81,35-81,63)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
            (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,44-81,51)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(81,35-81,63)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(81,35-81,63)
              (= @x2 (FStar.Int32.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 16))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 32)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(81,54-81,61)
               (FStar.Int.size (FStar.Int16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,23-82,56)
        (FStar.Int.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
    :qid refinement_interpretation_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
  :named refinement_interpretation_Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; haseq for Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_99be29c5f33c48c1672d3faa43f9cdfd))
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x @% Prims.pow2 32 == any_result ==>
;           FStar.Int.size (FStar.Int16.v x @% Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.Int.int_t 32).
;               return_val == FStar.Int16.v x @% Prims.pow2 32 ==>
;               FStar.Int16.v x @% Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.Int32.t).
;                   FStar.Int32.v pure_result = FStar.Int16.v x @% Prims.pow2 32 ==>
;                   FStar.Int32.int_to_t (FStar.Int16.v x @% Prims.pow2 32) == pure_result ==>
;                   FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int16.v x @% Prims.pow2 32)) =
;                   FStar.Int16.v x))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_int32’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(82,48-82,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(82,23-82,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(82,27-82,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(82,27-82,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(82,27-82,35)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(81,35-82,56); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(82,48-82,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(82,23-82,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(82,27-82,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(82,27-82,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(82,27-82,35)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(81,35-82,56); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(82,48-82,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(82,23-82,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(82,27-82,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(82,27-82,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(82,27-82,35)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(81,35-82,56); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int32, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(82,48-82,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(82,48-82,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(82,48-82,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(82,23-82,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(82,27-82,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(82,23-82,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(82,36-82,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(82,23-82,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(82,23-82,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(82,27-82,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(82,27-82,35)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(81,35-82,56); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(81,44-81,61); use=FStar.Int.Cast.fst(82,23-82,56)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int16.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_int8’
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
   ;; def=FStar.Int.Cast.fst(85,0-85,75); use=FStar.Int.Cast.fst(85,0-85,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(85,22-85,75); use=FStar.Int.Cast.fst(85,22-85,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(85,66-85,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(85,66-85,72)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(85,66-85,72)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(85,66-85,72)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(85,66-85,72)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(85,66-85,72)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.Int16.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.Int16.v x @% Prims.pow2 8 ==>
;               FStar.Int16.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.Int16.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.Int16.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.Int16.v x @% Prims.pow2 8)) =
;                   FStar.Int16.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_int8’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(87,22-87,53)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(87,46-87,52)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(87,46-87,52)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(87,46-87,52)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(87,46-87,52)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(87,46-87,52)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(87,46-87,52)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(87,22-87,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(87,22-87,53)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(87,22-87,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(87,25-87,53)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(87,22-87,53)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(87,34-87,53)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(87,34-87,53)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(87,34-87,53)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(87,22-87,53)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(87,22-87,53)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(87,22-87,53)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(87,25-87,33)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(87,25-87,33)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(85,35-87,53); use=FStar.Int.Cast.fst(87,22-87,53)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(85,44-85,73); use=FStar.Int.Cast.fst(87,22-87,53)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(85,44-85,73); use=FStar.Int.Cast.fst(87,22-87,53)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int16_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a8ce8a30c934a9cee3859f020c8d307b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a8ce8a30c934a9cee3859f020c8d307b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a8ce8a30c934a9cee3859f020c8d307b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,35-89,63)
        (FStar.Int.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
    :qid refinement_interpretation_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
  :named refinement_interpretation_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; haseq for Tm_refine_a8ce8a30c934a9cee3859f020c8d307b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.Int.size (FStar.Int64.v b) 32) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.Int.size x 32}).
;         return_val == FStar.Int64.v b ==>
;         FStar.Int.size (FStar.Int32.v a) 32 ==>
;         FStar.Int.size (FStar.Int32.v a) 64 \/ FStar.Int.size (FStar.Int32.v a) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_int64’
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
   ;; def=FStar.Int.Cast.fst(89,0-89,63); use=FStar.Int.Cast.fst(89,0-89,63)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(89,22-89,63); use=FStar.Int.Cast.fst(89,22-89,63)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(89,35-89,63)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,44-89,51)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(89,35-89,63)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_a8ce8a30c934a9cee3859f020c8d307b)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(89,35-89,63)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
               (FStar.Int.size (FStar.Int32.v @x0) (BoxInt 32))))
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
               (FStar.Int.size (FStar.Int32.v @x0) (BoxInt 64)))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(89,54-89,61)
               (FStar.Int.size (FStar.Int32.v @x0) (BoxInt 32)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a8ce8a30c934a9cee3859f020c8d307b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a8ce8a30c934a9cee3859f020c8d307b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a8ce8a30c934a9cee3859f020c8d307b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,23-90,56)
        (FStar.Int.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
    :qid refinement_interpretation_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
  :named refinement_interpretation_Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; haseq for Tm_refine_a8ce8a30c934a9cee3859f020c8d307b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a8ce8a30c934a9cee3859f020c8d307b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a8ce8a30c934a9cee3859f020c8d307b))
; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 > 0 /\ Prims.pow2 64 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x @% Prims.pow2 64 == any_result ==>
;           FStar.Int.size (FStar.Int32.v x @% Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.Int.int_t 64).
;               return_val == FStar.Int32.v x @% Prims.pow2 64 ==>
;               FStar.Int32.v x @% Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.Int64.t).
;                   FStar.Int64.v pure_result = FStar.Int32.v x @% Prims.pow2 64 ==>
;                   FStar.Int64.int_to_t (FStar.Int32.v x @% Prims.pow2 64) == pure_result ==>
;                   FStar.Int64.v (FStar.Int64.int_to_t (FStar.Int32.v x @% Prims.pow2 64)) =
;                   FStar.Int32.v x))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_int64’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(90,23-90,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(90,48-90,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(90,48-90,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(90,48-90,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(90,48-90,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(90,48-90,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(90,48-90,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(90,23-90,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(90,23-90,56)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(90,23-90,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(90,27-90,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(90,23-90,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,36-90,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,36-90,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(90,36-90,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(90,23-90,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(90,23-90,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(90,23-90,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(90,27-90,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(90,27-90,35)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(89,35-90,56); use=FStar.Int.Cast.fst(90,23-90,56)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(89,44-89,61); use=FStar.Int.Cast.fst(90,23-90,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(89,44-89,61); use=FStar.Int.Cast.fst(90,23-90,56)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int32.v @x0))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_int16’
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
   ;; def=FStar.Int.Cast.fst(93,0-93,76); use=FStar.Int.Cast.fst(93,0-93,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(93,22-93,76); use=FStar.Int.Cast.fst(93,22-93,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(93,66-93,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(93,66-93,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(93,66-93,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(93,66-93,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(93,66-93,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(93,66-93,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x @% Prims.pow2 16 == any_result ==>
;           FStar.Int.size (FStar.Int32.v x @% Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.Int.int_t 16).
;               return_val == FStar.Int32.v x @% Prims.pow2 16 ==>
;               FStar.Int32.v x @% Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.Int16.t).
;                   FStar.Int16.v pure_result = FStar.Int32.v x @% Prims.pow2 16 ==>
;                   FStar.Int16.int_to_t (FStar.Int32.v x @% Prims.pow2 16) == pure_result ==>
;                   FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int32.v x @% Prims.pow2 16)) =
;                   FStar.Int32.v x @% Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_int16’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(95,23-95,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(95,48-95,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(95,48-95,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(95,48-95,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(95,48-95,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(95,48-95,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(95,48-95,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(95,23-95,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(95,23-95,56)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(95,23-95,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int16.fsti(33,16-33,23); use=FStar.Int.Cast.fst(95,27-95,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(95,23-95,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(95,36-95,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(95,36-95,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(95,36-95,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(95,23-95,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(95,23-95,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.Int16.fsti(33,14-33,15); use=FStar.Int.Cast.fst(95,23-95,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(95,27-95,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int16.t Dummy_value))
                     ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(95,27-95,35)
                     (=
                      (FStar.Int16.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(93,35-95,56); use=FStar.Int.Cast.fst(95,23-95,56)
                     (=
                      (FStar.Int16.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(93,44-93,74); use=FStar.Int.Cast.fst(95,23-95,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(93,44-93,74); use=FStar.Int.Cast.fst(95,23-95,56)
                     (=
                      (FStar.Int16.v
                       (FStar.Int16.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_int8’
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
   ;; def=FStar.Int.Cast.fst(98,0-98,75); use=FStar.Int.Cast.fst(98,0-98,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(98,22-98,75); use=FStar.Int.Cast.fst(98,22-98,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(98,66-98,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(98,66-98,72)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(98,66-98,72)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(98,66-98,72)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(98,66-98,72)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(98,66-98,72)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.Int32.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.Int32.v x @% Prims.pow2 8 ==>
;               FStar.Int32.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.Int32.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.Int32.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.Int32.v x @% Prims.pow2 8)) =
;                   FStar.Int32.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_int8’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(100,22-100,53)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(100,46-100,52)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(100,46-100,52)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(100,46-100,52)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(100,46-100,52)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(100,46-100,52)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(100,46-100,52)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(100,22-100,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(100,22-100,53)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(100,22-100,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(100,25-100,53)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(100,22-100,53)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(100,34-100,53)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(100,34-100,53)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(100,34-100,53)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(100,22-100,53)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(100,22-100,53)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(100,22-100,53)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(100,25-100,33)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(100,25-100,33)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(98,35-100,53); use=FStar.Int.Cast.fst(100,22-100,53)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(98,44-98,73); use=FStar.Int.Cast.fst(100,22-100,53)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(98,44-98,73); use=FStar.Int.Cast.fst(100,22-100,53)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int32_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_int32’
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
   ;; def=FStar.Int.Cast.fst(103,0-103,76); use=FStar.Int.Cast.fst(103,0-103,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(103,22-103,76); use=FStar.Int.Cast.fst(103,22-103,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(103,66-103,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(103,66-103,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(103,66-103,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(103,66-103,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(103,66-103,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(103,66-103,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x @% Prims.pow2 32 == any_result ==>
;           FStar.Int.size (FStar.Int64.v x @% Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.Int.int_t 32).
;               return_val == FStar.Int64.v x @% Prims.pow2 32 ==>
;               FStar.Int64.v x @% Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.Int32.t).
;                   FStar.Int32.v pure_result = FStar.Int64.v x @% Prims.pow2 32 ==>
;                   FStar.Int32.int_to_t (FStar.Int64.v x @% Prims.pow2 32) == pure_result ==>
;                   FStar.Int32.v (FStar.Int32.int_to_t (FStar.Int64.v x @% Prims.pow2 32)) =
;                   FStar.Int64.v x @% Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_int32’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(105,23-105,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(105,48-105,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(105,48-105,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(105,48-105,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(105,48-105,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(105,48-105,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(105,48-105,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(105,23-105,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(105,23-105,56)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(105,23-105,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(105,27-105,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(105,23-105,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(105,36-105,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(105,36-105,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(105,36-105,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(105,23-105,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(105,23-105,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(105,23-105,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(105,27-105,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(105,27-105,35)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(103,35-105,56); use=FStar.Int.Cast.fst(105,23-105,56)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(103,44-103,74); use=FStar.Int.Cast.fst(105,23-105,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(103,44-103,74); use=FStar.Int.Cast.fst(105,23-105,56)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_int16’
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
   ;; def=FStar.Int.Cast.fst(108,0-108,76); use=FStar.Int.Cast.fst(108,0-108,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(108,22-108,76); use=FStar.Int.Cast.fst(108,22-108,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(108,66-108,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(108,66-108,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(108,66-108,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(108,66-108,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(108,66-108,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(108,66-108,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x @% Prims.pow2 16 == any_result ==>
;           FStar.Int.size (FStar.Int64.v x @% Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.Int.int_t 16).
;               return_val == FStar.Int64.v x @% Prims.pow2 16 ==>
;               FStar.Int64.v x @% Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.Int16.t).
;                   FStar.Int16.v pure_result = FStar.Int64.v x @% Prims.pow2 16 ==>
;                   FStar.Int16.int_to_t (FStar.Int64.v x @% Prims.pow2 16) == pure_result ==>
;                   FStar.Int16.v (FStar.Int16.int_to_t (FStar.Int64.v x @% Prims.pow2 16)) =
;                   FStar.Int64.v x @% Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_int16’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(110,23-110,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(110,48-110,55)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(110,48-110,55)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(110,48-110,55)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(110,48-110,55)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(110,48-110,55)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(110,48-110,55)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(110,23-110,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(110,23-110,56)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(110,23-110,56)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int16.fsti(33,16-33,23); use=FStar.Int.Cast.fst(110,27-110,56)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(110,23-110,56)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(110,36-110,56)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(110,36-110,56)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(110,36-110,56)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(110,23-110,56)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(110,23-110,56)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.Int16.fsti(33,14-33,15); use=FStar.Int.Cast.fst(110,23-110,56)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(110,27-110,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int16.t Dummy_value))
                     ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(110,27-110,35)
                     (=
                      (FStar.Int16.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(108,35-110,56); use=FStar.Int.Cast.fst(110,23-110,56)
                     (=
                      (FStar.Int16.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(108,44-108,74); use=FStar.Int.Cast.fst(110,23-110,56)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(108,44-108,74); use=FStar.Int.Cast.fst(110,23-110,56)
                     (=
                      (FStar.Int16.v
                       (FStar.Int16.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_int8’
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
   ;; def=FStar.Int.Cast.fst(113,0-113,75); use=FStar.Int.Cast.fst(113,0-113,75)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(113,22-113,75); use=FStar.Int.Cast.fst(113,22-113,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(113,66-113,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(113,66-113,72)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(113,66-113,72)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(113,66-113,72)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(113,66-113,72)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(113,66-113,72)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.Int64.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.Int64.v x @% Prims.pow2 8 ==>
;               FStar.Int64.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.Int64.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.Int64.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.Int64.v x @% Prims.pow2 8)) =
;                   FStar.Int64.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_int8’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(115,22-115,53)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(115,46-115,52)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(115,46-115,52)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(115,46-115,52)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(115,46-115,52)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(115,46-115,52)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(115,46-115,52)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(115,22-115,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(115,22-115,53)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(115,22-115,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(115,25-115,53)
              (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(115,22-115,53)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(115,34-115,53)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(115,34-115,53)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(115,34-115,53)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(115,22-115,53)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(115,22-115,53)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(115,22-115,53)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(115,25-115,33)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(115,25-115,33)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(113,35-115,53); use=FStar.Int.Cast.fst(115,22-115,53)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(113,44-113,73); use=FStar.Int.Cast.fst(115,22-115,53)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(113,44-113,73); use=FStar.Int.Cast.fst(115,22-115,53)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.int64_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,34-119,61)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,34-119,61)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,34-119,61)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,34-119,61)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,34-119,61)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,34-119,61)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
    :qid refinement_interpretation_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
  :named refinement_interpretation_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; haseq for Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.UInt.size (FStar.Int64.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.UInt.size x 8}).
;         return_val == FStar.Int64.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.Int.size (FStar.UInt8.v a) 64 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_int64’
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
   ;; def=FStar.Int.Cast.fst(119,0-119,61); use=FStar.Int.Cast.fst(119,0-119,61)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(119,22-119,61); use=FStar.Int.Cast.fst(119,22-119,61)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(119,34-119,61)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,43-119,50)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,43-119,50)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,43-119,50)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,43-119,50)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,43-119,50)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,43-119,50)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,43-119,50)
             (FStar.UInt.size (FStar.Int64.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(119,34-119,61)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(119,34-119,61)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,53-119,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,53-119,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,53-119,59)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,53-119,59)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(119,53-119,59)
               (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,53-119,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(119,53-119,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,23-120,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,23-120,44)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(120,23-120,44)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(120,23-120,44)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,23-120,44)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,23-120,44)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
    :qid refinement_interpretation_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
  :named refinement_interpretation_Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; haseq for Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_66b01e5a04cd5e59f9a6490d74f9c117))
; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v x) 8 ==> FStar.Int.size (FStar.UInt8.v x) 64) /\
;   (forall (return_val: FStar.Int.int_t 64).
;       return_val == FStar.UInt8.v x ==>
;       (forall (pure_result: FStar.Int64.t).
;           FStar.Int64.v pure_result = FStar.UInt8.v x ==>
;           FStar.Int64.int_to_t (FStar.UInt8.v x) == pure_result ==>
;           FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt8.v x)) = FStar.UInt8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_int64’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(120,23-120,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,36-120,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(120,36-120,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(120,36-120,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(120,36-120,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(120,36-120,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(120,23-120,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(120,23-120,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(120,27-120,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(120,27-120,35)
              (= (FStar.Int64.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(119,34-120,44); use=FStar.Int.Cast.fst(120,23-120,44)
              (= (FStar.Int64.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(119,43-119,59); use=FStar.Int.Cast.fst(120,23-120,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(119,43-119,59); use=FStar.Int.Cast.fst(120,23-120,44)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,34-122,61)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,34-122,61)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,34-122,61)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,34-122,61)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,34-122,61)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,34-122,61)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
    :qid refinement_interpretation_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
  :named refinement_interpretation_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; haseq for Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (FStar.Int.size (FStar.Int32.v b) 32 ==>
;       FStar.Int.size (FStar.Int32.v b) 32 \/ FStar.UInt.size (FStar.Int32.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 32 \/ FStar.UInt.size x 8}).
;         return_val == FStar.Int32.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.Int.size (FStar.UInt8.v a) 32 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_int32’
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
   ;; def=FStar.Int.Cast.fst(122,0-122,61); use=FStar.Int.Cast.fst(122,0-122,61)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(122,22-122,61); use=FStar.Int.Cast.fst(122,22-122,61)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(122,34-122,61)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,43-122,50)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,43-122,50)
            (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,43-122,50)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,43-122,50)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,43-122,50)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,43-122,50)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,43-122,50)
             (FStar.UInt.size (FStar.Int32.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(122,34-122,61)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(122,34-122,61)
              (= @x2 (FStar.Int32.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,53-122,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,53-122,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,53-122,59)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,53-122,59)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(122,53-122,59)
               (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 32)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,53-122,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(122,53-122,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,23-123,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,23-123,44)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(123,23-123,44)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(123,23-123,44)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,23-123,44)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,23-123,44)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
    :qid refinement_interpretation_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
  :named refinement_interpretation_Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; haseq for Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_30f54be659cb3068ff6b4d29fbfd37b9))
; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v x) 8 ==> FStar.Int.size (FStar.UInt8.v x) 32) /\
;   (forall (return_val: FStar.Int.int_t 32).
;       return_val == FStar.UInt8.v x ==>
;       (forall (pure_result: FStar.Int32.t).
;           FStar.Int32.v pure_result = FStar.UInt8.v x ==>
;           FStar.Int32.int_to_t (FStar.UInt8.v x) == pure_result ==>
;           FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt8.v x)) = FStar.UInt8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_int32’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(123,23-123,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,36-123,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(123,36-123,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(123,36-123,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(123,36-123,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(123,36-123,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(123,23-123,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(123,23-123,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(123,27-123,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(123,27-123,35)
              (= (FStar.Int32.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(122,34-123,44); use=FStar.Int.Cast.fst(123,23-123,44)
              (= (FStar.Int32.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(122,43-122,59); use=FStar.Int.Cast.fst(123,23-123,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(122,43-122,59); use=FStar.Int.Cast.fst(123,23-123,44)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,34-125,61)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,34-125,61)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,34-125,61)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,34-125,61)
        (FStar.Int.size @x1 (BoxInt 16)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,34-125,61)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,34-125,61)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
    :qid refinement_interpretation_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
  :named refinement_interpretation_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; haseq for Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (FStar.Int.size (FStar.Int16.v b) 16 ==>
;       FStar.Int.size (FStar.Int16.v b) 16 \/ FStar.UInt.size (FStar.Int16.v b) 8) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 16 \/ FStar.UInt.size x 8}).
;         return_val == FStar.Int16.v b ==>
;         FStar.UInt.size (FStar.UInt8.v a) 8 ==>
;         FStar.Int.size (FStar.UInt8.v a) 16 \/ FStar.UInt.size (FStar.UInt8.v a) 8)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_int16’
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
   ;; def=FStar.Int.Cast.fst(125,0-125,61); use=FStar.Int.Cast.fst(125,0-125,61)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(125,22-125,61); use=FStar.Int.Cast.fst(125,22-125,61)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int16.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(125,34-125,61)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,43-125,50)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,43-125,50)
            (FStar.Int.size (FStar.Int16.v @x1) (BoxInt 16)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,43-125,50)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,43-125,50)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,43-125,50)
             (FStar.Int.size (FStar.Int16.v @x1) (BoxInt 16)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,43-125,50)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,43-125,50)
             (FStar.UInt.size (FStar.Int16.v @x1) (BoxInt 8)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(125,34-125,61)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(125,34-125,61)
              (= @x2 (FStar.Int16.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,53-125,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,53-125,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,53-125,59)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,53-125,59)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(125,53-125,59)
               (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 16)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,53-125,59)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(125,53-125,59)
               (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,23-126,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,23-126,44)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,23-126,44)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,23-126,44)
        (FStar.Int.size @x1 (BoxInt 16)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,23-126,44)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,23-126,44)
        (FStar.UInt.size @x1 (BoxInt 8))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
    :qid refinement_interpretation_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
  :named refinement_interpretation_Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; haseq for Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0fa467ad3d3ad969314aac98bb8e0d1b))
; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt8.v x) 8 ==> FStar.Int.size (FStar.UInt8.v x) 16) /\
;   (forall (return_val: FStar.Int.int_t 16).
;       return_val == FStar.UInt8.v x ==>
;       (forall (pure_result: FStar.Int16.t).
;           FStar.Int16.v pure_result = FStar.UInt8.v x ==>
;           FStar.Int16.int_to_t (FStar.UInt8.v x) == pure_result ==>
;           FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt8.v x)) = FStar.UInt8.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_int16’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(126,23-126,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(126,23-126,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(126,23-126,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(126,27-126,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(126,27-126,35)
              (= (FStar.Int16.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(125,34-126,44); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(126,23-126,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(126,23-126,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(126,23-126,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(126,27-126,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(126,27-126,35)
              (= (FStar.Int16.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(125,34-126,44); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(126,23-126,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(126,23-126,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(126,23-126,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(126,27-126,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(126,27-126,35)
              (= (FStar.Int16.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(125,34-126,44); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int16, 2)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(126,23-126,44)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(126,36-126,44)
         (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(126,36-126,44)
          (FStar.Int.size (FStar.UInt8.v @x0) (BoxInt 16)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(126,23-126,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 16)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(126,23-126,44)
           (= @x1 (FStar.UInt8.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(126,27-126,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int16.t Dummy_value))
              ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(126,27-126,35)
              (= (FStar.Int16.v @x2) (FStar.UInt8.v @x0))
              ;; def=FStar.Int.Cast.fst(125,34-126,44); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.int_to_t (FStar.UInt8.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(125,43-125,59); use=FStar.Int.Cast.fst(126,23-126,44)
              (= (FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt8.v @x0))) (FStar.UInt8.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint8_to_int8’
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
   ;; def=FStar.Int.Cast.fst(129,0-129,73); use=FStar.Int.Cast.fst(129,0-129,73)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(129,22-129,73); use=FStar.Int.Cast.fst(129,22-129,73)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(129,64-129,70)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(129,64-129,70)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(129,64-129,70)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(129,64-129,70)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(129,64-129,70)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(129,64-129,70)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt8.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.UInt8.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.UInt8.v x @% Prims.pow2 8 ==>
;               FStar.UInt8.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.UInt8.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.UInt8.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.UInt8.v x @% Prims.pow2 8)) =
;                   FStar.UInt8.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint8_to_int8’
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
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(131,22-131,52)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(131,45-131,51)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(131,45-131,51)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(131,45-131,51)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(131,45-131,51)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(131,45-131,51)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(131,45-131,51)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(131,22-131,52)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(131,22-131,52)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(131,22-131,52)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(131,25-131,52)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(131,22-131,52)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(131,34-131,52)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(131,34-131,52)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(131,34-131,52)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(131,22-131,52)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(131,22-131,52)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(131,22-131,52)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(131,25-131,33)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(131,25-131,33)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(129,34-131,52); use=FStar.Int.Cast.fst(131,22-131,52)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(129,43-129,71); use=FStar.Int.Cast.fst(131,22-131,52)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(129,43-129,71); use=FStar.Int.Cast.fst(131,22-131,52)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt8.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint8_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,36-133,64)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,36-133,64)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,36-133,64)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,36-133,64)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,36-133,64)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,36-133,64)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
    :qid refinement_interpretation_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
  :named refinement_interpretation_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; haseq for Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.UInt.size (FStar.Int64.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.UInt.size x 16}).
;         return_val == FStar.Int64.v b ==>
;         FStar.UInt.size (FStar.UInt16.v a) 16 ==>
;         FStar.Int.size (FStar.UInt16.v a) 64 \/ FStar.UInt.size (FStar.UInt16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_int64’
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
   ;; def=FStar.Int.Cast.fst(133,0-133,64); use=FStar.Int.Cast.fst(133,0-133,64)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(133,23-133,64); use=FStar.Int.Cast.fst(133,23-133,64)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(133,36-133,64)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,45-133,52)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,45-133,52)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,45-133,52)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,45-133,52)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,45-133,52)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,45-133,52)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,45-133,52)
             (FStar.UInt.size (FStar.Int64.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(133,36-133,64)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(133,36-133,64)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,55-133,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,55-133,62)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,55-133,62)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,55-133,62)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(133,55-133,62)
               (FStar.Int.size (FStar.UInt16.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,55-133,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(133,55-133,62)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,24-134,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,24-134,46)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(134,24-134,46)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(134,24-134,46)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,24-134,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,24-134,46)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
    :qid refinement_interpretation_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
  :named refinement_interpretation_Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; haseq for Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_d601f2d8d86bb81cb4e53ef7f6de8606))
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt16.v x) 16 ==> FStar.Int.size (FStar.UInt16.v x) 64) /\
;   (forall (return_val: FStar.Int.int_t 64).
;       return_val == FStar.UInt16.v x ==>
;       (forall (pure_result: FStar.Int64.t).
;           FStar.Int64.v pure_result = FStar.UInt16.v x ==>
;           FStar.Int64.int_to_t (FStar.UInt16.v x) == pure_result ==>
;           FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt16.v x)) = FStar.UInt16.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_int64’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(134,24-134,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,37-134,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(134,37-134,46)
         (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(134,37-134,46)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(134,37-134,46)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(134,37-134,46)
          (FStar.Int.size (FStar.UInt16.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(134,24-134,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(134,24-134,46)
           (= @x1 (FStar.UInt16.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(134,28-134,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(134,28-134,36)
              (= (FStar.Int64.v @x2) (FStar.UInt16.v @x0))
              ;; def=FStar.Int.Cast.fst(133,36-134,46); use=FStar.Int.Cast.fst(134,24-134,46)
              (= (FStar.Int64.int_to_t (FStar.UInt16.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(133,45-133,62); use=FStar.Int.Cast.fst(134,24-134,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(133,45-133,62); use=FStar.Int.Cast.fst(134,24-134,46)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt16.v @x0))) (FStar.UInt16.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_38a73e5144d443b0875e11c634d849b2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_38a73e5144d443b0875e11c634d849b2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_38a73e5144d443b0875e11c634d849b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,36-136,64)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_38a73e5144d443b0875e11c634d849b2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,36-136,64)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,36-136,64)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,36-136,64)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,36-136,64)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,36-136,64)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_38a73e5144d443b0875e11c634d849b2))
    :qid refinement_interpretation_Tm_refine_38a73e5144d443b0875e11c634d849b2))
  :named refinement_interpretation_Tm_refine_38a73e5144d443b0875e11c634d849b2))
; haseq for Tm_refine_38a73e5144d443b0875e11c634d849b2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_38a73e5144d443b0875e11c634d849b2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_38a73e5144d443b0875e11c634d849b2))
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (FStar.Int.size (FStar.Int32.v b) 32 ==>
;       FStar.Int.size (FStar.Int32.v b) 32 \/ FStar.UInt.size (FStar.Int32.v b) 16) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 32 \/ FStar.UInt.size x 16}).
;         return_val == FStar.Int32.v b ==>
;         FStar.UInt.size (FStar.UInt16.v a) 16 ==>
;         FStar.Int.size (FStar.UInt16.v a) 32 \/ FStar.UInt.size (FStar.UInt16.v a) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_int32’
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
   ;; def=FStar.Int.Cast.fst(136,0-136,64); use=FStar.Int.Cast.fst(136,0-136,64)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(136,23-136,64); use=FStar.Int.Cast.fst(136,23-136,64)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(136,36-136,64)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,45-136,52)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,45-136,52)
            (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,45-136,52)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,45-136,52)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,45-136,52)
             (FStar.Int.size (FStar.Int32.v @x1) (BoxInt 32)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,45-136,52)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,45-136,52)
             (FStar.UInt.size (FStar.Int32.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(136,36-136,64)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_38a73e5144d443b0875e11c634d849b2)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(136,36-136,64)
              (= @x2 (FStar.Int32.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,55-136,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,55-136,62)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,55-136,62)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,55-136,62)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(136,55-136,62)
               (FStar.Int.size (FStar.UInt16.v @x0) (BoxInt 32)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,55-136,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(136,55-136,62)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_38a73e5144d443b0875e11c634d849b2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_38a73e5144d443b0875e11c634d849b2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_38a73e5144d443b0875e11c634d849b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,24-137,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_38a73e5144d443b0875e11c634d849b2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,24-137,46)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(137,24-137,46)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(137,24-137,46)
        (FStar.Int.size @x1 (BoxInt 32)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,24-137,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,24-137,46)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_38a73e5144d443b0875e11c634d849b2))
    :qid refinement_interpretation_Tm_refine_38a73e5144d443b0875e11c634d849b2))
  :named refinement_interpretation_Tm_refine_38a73e5144d443b0875e11c634d849b2))
; haseq for Tm_refine_38a73e5144d443b0875e11c634d849b2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_38a73e5144d443b0875e11c634d849b2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_38a73e5144d443b0875e11c634d849b2))
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt16.v x) 16 ==> FStar.Int.size (FStar.UInt16.v x) 32) /\
;   (forall (return_val: FStar.Int.int_t 32).
;       return_val == FStar.UInt16.v x ==>
;       (forall (pure_result: FStar.Int32.t).
;           FStar.Int32.v pure_result = FStar.UInt16.v x ==>
;           FStar.Int32.int_to_t (FStar.UInt16.v x) == pure_result ==>
;           FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt16.v x)) = FStar.UInt16.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_int32’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(137,24-137,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,37-137,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(137,37-137,46)
         (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(137,37-137,46)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(137,37-137,46)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(137,37-137,46)
          (FStar.Int.size (FStar.UInt16.v @x0) (BoxInt 32)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(137,24-137,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(137,24-137,46)
           (= @x1 (FStar.UInt16.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(137,28-137,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int32.t Dummy_value))
              ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(137,28-137,36)
              (= (FStar.Int32.v @x2) (FStar.UInt16.v @x0))
              ;; def=FStar.Int.Cast.fst(136,36-137,46); use=FStar.Int.Cast.fst(137,24-137,46)
              (= (FStar.Int32.int_to_t (FStar.UInt16.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(136,45-136,62); use=FStar.Int.Cast.fst(137,24-137,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(136,45-136,62); use=FStar.Int.Cast.fst(137,24-137,46)
              (= (FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt16.v @x0))) (FStar.UInt16.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_int16’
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
   ;; def=FStar.Int.Cast.fst(140,0-140,77); use=FStar.Int.Cast.fst(140,0-140,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(140,23-140,77); use=FStar.Int.Cast.fst(140,23-140,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(140,67-140,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(140,67-140,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(140,67-140,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(140,67-140,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(140,67-140,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(140,67-140,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt16.v x @% Prims.pow2 16 == any_result ==>
;           FStar.Int.size (FStar.UInt16.v x @% Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.Int.int_t 16).
;               return_val == FStar.UInt16.v x @% Prims.pow2 16 ==>
;               FStar.UInt16.v x @% Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.Int16.t).
;                   FStar.Int16.v pure_result = FStar.UInt16.v x @% Prims.pow2 16 ==>
;                   FStar.Int16.int_to_t (FStar.UInt16.v x @% Prims.pow2 16) == pure_result ==>
;                   FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt16.v x @% Prims.pow2 16)) =
;                   FStar.UInt16.v x @% Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_int16’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(142,24-142,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(142,49-142,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(142,49-142,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(142,49-142,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(142,49-142,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(142,49-142,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(142,49-142,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(142,24-142,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(142,24-142,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(142,24-142,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int16.fsti(33,16-33,23); use=FStar.Int.Cast.fst(142,28-142,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(142,24-142,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(142,37-142,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(142,37-142,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(142,37-142,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(142,24-142,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(142,24-142,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.Int16.fsti(33,14-33,15); use=FStar.Int.Cast.fst(142,24-142,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(142,28-142,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int16.t Dummy_value))
                     ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(142,28-142,36)
                     (=
                      (FStar.Int16.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(140,36-142,57); use=FStar.Int.Cast.fst(142,24-142,57)
                     (=
                      (FStar.Int16.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(140,45-140,75); use=FStar.Int.Cast.fst(142,24-142,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(140,45-140,75); use=FStar.Int.Cast.fst(142,24-142,57)
                     (=
                      (FStar.Int16.v
                       (FStar.Int16.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint16_to_int8’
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
   ;; def=FStar.Int.Cast.fst(145,0-145,76); use=FStar.Int.Cast.fst(145,0-145,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(145,23-145,76); use=FStar.Int.Cast.fst(145,23-145,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(145,67-145,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(145,67-145,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(145,67-145,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(145,67-145,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(145,67-145,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(145,67-145,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt16.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.UInt16.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.UInt16.v x @% Prims.pow2 8 ==>
;               FStar.UInt16.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.UInt16.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.UInt16.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.UInt16.v x @% Prims.pow2 8)) =
;                   FStar.UInt16.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_int8’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(147,23-147,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(147,47-147,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(147,47-147,53)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(147,47-147,53)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(147,47-147,53)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(147,47-147,53)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(147,47-147,53)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(147,23-147,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(147,23-147,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(147,23-147,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(147,26-147,54)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(147,23-147,54)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(147,35-147,54)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(147,35-147,54)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(147,35-147,54)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(147,23-147,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(147,23-147,54)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(147,23-147,54)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(147,26-147,34)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(147,26-147,34)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(145,36-147,54); use=FStar.Int.Cast.fst(147,23-147,54)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(145,45-145,74); use=FStar.Int.Cast.fst(147,23-147,54)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(145,45-145,74); use=FStar.Int.Cast.fst(147,23-147,54)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt16.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint16_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b5e6c055aa02f0fe99c3006bfade50de () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b5e6c055aa02f0fe99c3006bfade50de (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,36-149,64)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b5e6c055aa02f0fe99c3006bfade50de)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,36-149,64)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,36-149,64)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,36-149,64)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,36-149,64)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,36-149,64)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
    :qid refinement_interpretation_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
  :named refinement_interpretation_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; haseq for Tm_refine_b5e6c055aa02f0fe99c3006bfade50de
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (FStar.Int.size (FStar.Int64.v b) 64 ==>
;       FStar.Int.size (FStar.Int64.v b) 64 \/ FStar.UInt.size (FStar.Int64.v b) 32) /\
;     (forall (return_val: x: Prims.int{FStar.Int.size x 64 \/ FStar.UInt.size x 32}).
;         return_val == FStar.Int64.v b ==>
;         FStar.UInt.size (FStar.UInt32.v a) 32 ==>
;         FStar.Int.size (FStar.UInt32.v a) 64 \/ FStar.UInt.size (FStar.UInt32.v a) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_int64’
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
   ;; def=FStar.Int.Cast.fst(149,0-149,64); use=FStar.Int.Cast.fst(149,0-149,64)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(149,23-149,64); use=FStar.Int.Cast.fst(149,23-149,64)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Int64.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(149,36-149,64)
         (and
          (implies
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,45-149,52)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,45-149,52)
            (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,45-149,52)
           (or
            label_1
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,45-149,52)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,45-149,52)
             (FStar.Int.size (FStar.Int64.v @x1) (BoxInt 64)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,45-149,52)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,45-149,52)
             (FStar.UInt.size (FStar.Int64.v @x1) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(149,36-149,64)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_b5e6c055aa02f0fe99c3006bfade50de)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(149,36-149,64)
              (= @x2 (FStar.Int64.v @x1))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,55-149,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,55-149,62)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,55-149,62)
             (or
              label_2
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,55-149,62)
              (Valid
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(149,55-149,62)
               (FStar.Int.size (FStar.UInt32.v @x0) (BoxInt 64)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,55-149,62)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(149,55-149,62)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b5e6c055aa02f0fe99c3006bfade50de () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b5e6c055aa02f0fe99c3006bfade50de (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,24-150,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b5e6c055aa02f0fe99c3006bfade50de)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,24-150,46)
      (or
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(150,24-150,46)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(150,24-150,46)
        (FStar.Int.size @x1 (BoxInt 64)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,24-150,46)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,24-150,46)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
    :qid refinement_interpretation_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
  :named refinement_interpretation_Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; haseq for Tm_refine_b5e6c055aa02f0fe99c3006bfade50de
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b5e6c055aa02f0fe99c3006bfade50de))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b5e6c055aa02f0fe99c3006bfade50de))
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt32.v x) 32 ==> FStar.Int.size (FStar.UInt32.v x) 64) /\
;   (forall (return_val: FStar.Int.int_t 64).
;       return_val == FStar.UInt32.v x ==>
;       (forall (pure_result: FStar.Int64.t).
;           FStar.Int64.v pure_result = FStar.UInt32.v x ==>
;           FStar.Int64.int_to_t (FStar.UInt32.v x) == pure_result ==>
;           FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt32.v x)) = FStar.UInt32.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_int64’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(150,24-150,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,37-150,46)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(150,37-150,46)
         (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(150,37-150,46)
        (or
         label_1
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(150,37-150,46)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(150,37-150,46)
          (FStar.Int.size (FStar.UInt32.v @x0) (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(150,24-150,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Int.int_t (BoxInt 64)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(150,24-150,46)
           (= @x1 (FStar.UInt32.v @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(150,28-150,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(150,28-150,36)
              (= (FStar.Int64.v @x2) (FStar.UInt32.v @x0))
              ;; def=FStar.Int.Cast.fst(149,36-150,46); use=FStar.Int.Cast.fst(150,24-150,46)
              (= (FStar.Int64.int_to_t (FStar.UInt32.v @x0)) @x2))
             ;; def=FStar.Int.Cast.fst(149,45-149,62); use=FStar.Int.Cast.fst(150,24-150,46)
             (or
              label_2
              ;; def=FStar.Int.Cast.fst(149,45-149,62); use=FStar.Int.Cast.fst(150,24-150,46)
              (= (FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt32.v @x0))) (FStar.UInt32.v @x0))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_int32’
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
   ;; def=FStar.Int.Cast.fst(153,0-153,77); use=FStar.Int.Cast.fst(153,0-153,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(153,23-153,77); use=FStar.Int.Cast.fst(153,23-153,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(153,67-153,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(153,67-153,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(153,67-153,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(153,67-153,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(153,67-153,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(153,67-153,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt32.v x @% Prims.pow2 32 == any_result ==>
;           FStar.Int.size (FStar.UInt32.v x @% Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.Int.int_t 32).
;               return_val == FStar.UInt32.v x @% Prims.pow2 32 ==>
;               FStar.UInt32.v x @% Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.Int32.t).
;                   FStar.Int32.v pure_result = FStar.UInt32.v x @% Prims.pow2 32 ==>
;                   FStar.Int32.int_to_t (FStar.UInt32.v x @% Prims.pow2 32) == pure_result ==>
;                   FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt32.v x @% Prims.pow2 32)) =
;                   FStar.UInt32.v x @% Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_int32’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(155,24-155,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(155,49-155,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(155,49-155,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(155,49-155,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(155,49-155,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(155,49-155,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(155,49-155,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(155,24-155,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(155,24-155,57)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(155,24-155,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(155,28-155,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(155,24-155,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(155,37-155,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(155,37-155,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(155,37-155,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(155,24-155,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(155,24-155,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(155,24-155,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(155,28-155,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(155,28-155,36)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(153,36-155,57); use=FStar.Int.Cast.fst(155,24-155,57)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(153,45-153,75); use=FStar.Int.Cast.fst(155,24-155,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(153,45-153,75); use=FStar.Int.Cast.fst(155,24-155,57)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_int16’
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
   ;; def=FStar.Int.Cast.fst(158,0-158,77); use=FStar.Int.Cast.fst(158,0-158,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(158,23-158,77); use=FStar.Int.Cast.fst(158,23-158,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(158,67-158,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(158,67-158,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(158,67-158,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(158,67-158,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(158,67-158,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(158,67-158,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt32.v x @% Prims.pow2 16 == any_result ==>
;           FStar.Int.size (FStar.UInt32.v x @% Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.Int.int_t 16).
;               return_val == FStar.UInt32.v x @% Prims.pow2 16 ==>
;               FStar.UInt32.v x @% Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.Int16.t).
;                   FStar.Int16.v pure_result = FStar.UInt32.v x @% Prims.pow2 16 ==>
;                   FStar.Int16.int_to_t (FStar.UInt32.v x @% Prims.pow2 16) == pure_result ==>
;                   FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt32.v x @% Prims.pow2 16)) =
;                   FStar.UInt32.v x @% Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_int16’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(160,24-160,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(160,49-160,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(160,49-160,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(160,49-160,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(160,49-160,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(160,49-160,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(160,49-160,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(160,24-160,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(160,24-160,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(160,24-160,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int16.fsti(33,16-33,23); use=FStar.Int.Cast.fst(160,28-160,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(160,24-160,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(160,37-160,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(160,37-160,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(160,37-160,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(160,24-160,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(160,24-160,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.Int16.fsti(33,14-33,15); use=FStar.Int.Cast.fst(160,24-160,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(160,28-160,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int16.t Dummy_value))
                     ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(160,28-160,36)
                     (=
                      (FStar.Int16.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(158,36-160,57); use=FStar.Int.Cast.fst(160,24-160,57)
                     (=
                      (FStar.Int16.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(158,45-158,75); use=FStar.Int.Cast.fst(160,24-160,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(158,45-158,75); use=FStar.Int.Cast.fst(160,24-160,57)
                     (=
                      (FStar.Int16.v
                       (FStar.Int16.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint32_to_int8’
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
   ;; def=FStar.Int.Cast.fst(163,0-163,76); use=FStar.Int.Cast.fst(163,0-163,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(163,23-163,76); use=FStar.Int.Cast.fst(163,23-163,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(163,67-163,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(163,67-163,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(163,67-163,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(163,67-163,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(163,67-163,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(163,67-163,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt32.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.UInt32.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.UInt32.v x @% Prims.pow2 8 ==>
;               FStar.UInt32.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.UInt32.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.UInt32.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.UInt32.v x @% Prims.pow2 8)) =
;                   FStar.UInt32.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_int8’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(165,23-165,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(165,47-165,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(165,47-165,53)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(165,47-165,53)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(165,47-165,53)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(165,47-165,53)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(165,47-165,53)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(165,23-165,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(165,23-165,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(165,23-165,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(165,26-165,54)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(165,23-165,54)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(165,35-165,54)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(165,35-165,54)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(165,35-165,54)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(165,23-165,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(165,23-165,54)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(165,23-165,54)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(165,26-165,34)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(165,26-165,34)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(163,36-165,54); use=FStar.Int.Cast.fst(165,23-165,54)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(163,45-163,74); use=FStar.Int.Cast.fst(165,23-165,54)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(163,45-163,74); use=FStar.Int.Cast.fst(165,23-165,54)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt32.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint32_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int64.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 64 > 0 ==> Prims.pow2 64 > 0 /\ Prims.pow2 64 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_int64’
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
   ;; def=FStar.Int.Cast.fst(168,0-168,77); use=FStar.Int.Cast.fst(168,0-168,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(168,23-168,77); use=FStar.Int.Cast.fst(168,23-168,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int64.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(168,67-168,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(168,67-168,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(168,67-168,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(168,67-168,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(168,67-168,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(168,67-168,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 > 0 /\ Prims.pow2 64 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x @% Prims.pow2 64 == any_result ==>
;           FStar.Int.size (FStar.UInt64.v x @% Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.Int.int_t 64).
;               return_val == FStar.UInt64.v x @% Prims.pow2 64 ==>
;               FStar.UInt64.v x @% Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.Int64.t).
;                   FStar.Int64.v pure_result = FStar.UInt64.v x @% Prims.pow2 64 ==>
;                   FStar.Int64.int_to_t (FStar.UInt64.v x @% Prims.pow2 64) == pure_result ==>
;                   FStar.Int64.v (FStar.Int64.int_to_t (FStar.UInt64.v x @% Prims.pow2 64)) =
;                   FStar.UInt64.v x @% Prims.pow2 64))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_int64’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(170,24-170,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(170,49-170,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(170,49-170,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(170,49-170,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(170,49-170,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(170,49-170,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(170,49-170,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 64)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(170,24-170,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(170,24-170,57)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(170,24-170,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int64.fsti(33,16-33,23); use=FStar.Int.Cast.fst(170,28-170,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(170,24-170,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(170,37-170,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(170,37-170,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(170,37-170,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(170,24-170,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(170,24-170,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.Int.Cast.fst(170,24-170,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(170,28-170,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int64.t Dummy_value))
                     ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int.Cast.fst(170,28-170,36)
                     (=
                      (FStar.Int64.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(168,36-170,57); use=FStar.Int.Cast.fst(170,24-170,57)
                     (=
                      (FStar.Int64.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(168,45-168,75); use=FStar.Int.Cast.fst(170,24-170,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(168,45-168,75); use=FStar.Int.Cast.fst(170,24-170,57)
                     (=
                      (FStar.Int64.v
                       (FStar.Int64.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 64))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int32.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_int32’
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
   ;; def=FStar.Int.Cast.fst(173,0-173,77); use=FStar.Int.Cast.fst(173,0-173,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(173,23-173,77); use=FStar.Int.Cast.fst(173,23-173,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(173,67-173,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(173,67-173,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(173,67-173,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(173,67-173,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(173,67-173,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(173,67-173,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 > 0 /\ Prims.pow2 32 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x @% Prims.pow2 32 == any_result ==>
;           FStar.Int.size (FStar.UInt64.v x @% Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.Int.int_t 32).
;               return_val == FStar.UInt64.v x @% Prims.pow2 32 ==>
;               FStar.UInt64.v x @% Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.Int32.t).
;                   FStar.Int32.v pure_result = FStar.UInt64.v x @% Prims.pow2 32 ==>
;                   FStar.Int32.int_to_t (FStar.UInt64.v x @% Prims.pow2 32) == pure_result ==>
;                   FStar.Int32.v (FStar.Int32.int_to_t (FStar.UInt64.v x @% Prims.pow2 32)) =
;                   FStar.UInt64.v x @% Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_int32’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(175,24-175,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(175,49-175,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(175,49-175,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(175,49-175,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(175,49-175,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(175,49-175,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(175,49-175,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 32)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(175,24-175,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(175,24-175,57)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(175,24-175,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int32.fsti(33,16-33,23); use=FStar.Int.Cast.fst(175,28-175,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(175,24-175,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(175,37-175,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(175,37-175,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(175,37-175,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(175,24-175,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(175,24-175,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.Int32.fsti(33,14-33,15); use=FStar.Int.Cast.fst(175,24-175,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(175,28-175,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int32.t Dummy_value))
                     ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int.Cast.fst(175,28-175,36)
                     (=
                      (FStar.Int32.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(173,36-175,57); use=FStar.Int.Cast.fst(175,24-175,57)
                     (=
                      (FStar.Int32.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(173,45-173,75); use=FStar.Int.Cast.fst(175,24-175,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(173,45-173,75); use=FStar.Int.Cast.fst(175,24-175,57)
                     (=
                      (FStar.Int32.v
                       (FStar.Int32.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int16.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_int16’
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
   ;; def=FStar.Int.Cast.fst(178,0-178,77); use=FStar.Int.Cast.fst(178,0-178,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(178,23-178,77); use=FStar.Int.Cast.fst(178,23-178,77)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(178,67-178,74)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(178,67-178,74)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(178,67-178,74)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(178,67-178,74)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(178,67-178,74)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(178,67-178,74)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 > 0 /\ Prims.pow2 16 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x @% Prims.pow2 16 == any_result ==>
;           FStar.Int.size (FStar.UInt64.v x @% Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.Int.int_t 16).
;               return_val == FStar.UInt64.v x @% Prims.pow2 16 ==>
;               FStar.UInt64.v x @% Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.Int16.t).
;                   FStar.Int16.v pure_result = FStar.UInt64.v x @% Prims.pow2 16 ==>
;                   FStar.Int16.int_to_t (FStar.UInt64.v x @% Prims.pow2 16) == pure_result ==>
;                   FStar.Int16.v (FStar.Int16.int_to_t (FStar.UInt64.v x @% Prims.pow2 16)) =
;                   FStar.UInt64.v x @% Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_int16’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(180,24-180,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(180,49-180,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(180,49-180,56)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(180,49-180,56)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(180,49-180,56)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(180,49-180,56)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(180,49-180,56)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 16)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(180,24-180,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(180,24-180,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(180,24-180,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int16.fsti(33,16-33,23); use=FStar.Int.Cast.fst(180,28-180,57)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(180,24-180,57)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(180,37-180,57)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(180,37-180,57)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(180,37-180,57)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(180,24-180,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(180,24-180,57)
                  (=
                   @x3
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.Int16.fsti(33,14-33,15); use=FStar.Int.Cast.fst(180,24-180,57)
                  (=
                   (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16)))
                   @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(180,28-180,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int16.t Dummy_value))
                     ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int.Cast.fst(180,28-180,36)
                     (=
                      (FStar.Int16.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(178,36-180,57); use=FStar.Int.Cast.fst(180,24-180,57)
                     (=
                      (FStar.Int16.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(178,45-178,75); use=FStar.Int.Cast.fst(180,24-180,57)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(178,45-178,75); use=FStar.Int.Cast.fst(180,24-180,57)
                     (=
                      (FStar.Int16.v
                       (FStar.Int16.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Int8.t).
;     (* - Subtyping check failed\n  - Expected type p: Prims.int{p > 0 /\ p % 2 = 0} got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.uint64_to_int8’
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
   ;; def=FStar.Int.Cast.fst(183,0-183,76); use=FStar.Int.Cast.fst(183,0-183,76)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(183,23-183,76); use=FStar.Int.Cast.fst(183,23-183,76)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Int8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(183,67-183,73)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(183,67-183,73)
         (and
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(183,67-183,73)
          (or
           label_1
           ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(183,67-183,73)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(183,67-183,73)
          (or
           label_2
           ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(183,67-183,73)
           (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 > 0 /\ Prims.pow2 8 % 2 = 0) /\
;   (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x @% Prims.pow2 8 == any_result ==>
;           FStar.Int.size (FStar.UInt64.v x @% Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.Int.int_t 8).
;               return_val == FStar.UInt64.v x @% Prims.pow2 8 ==>
;               FStar.UInt64.v x @% Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.Int8.t).
;                   FStar.Int8.v pure_result = FStar.UInt64.v x @% Prims.pow2 8 ==>
;                   FStar.Int8.int_to_t (FStar.UInt64.v x @% Prims.pow2 8) == pure_result ==>
;                   FStar.Int8.v (FStar.Int8.int_to_t (FStar.UInt64.v x @% Prims.pow2 8)) =
;                   FStar.UInt64.v x @% Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_int8’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(185,23-185,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(185,47-185,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.Cast.fst(185,47-185,53)
        (and
         ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(185,47-185,53)
         (or
          label_1
          ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.Cast.fst(185,47-185,53)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(185,47-185,53)
         (or
          label_2
          ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.Cast.fst(185,47-185,53)
          (= (Prims.op_Modulus (Prims.pow2 (BoxInt 8)) (BoxInt 2)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(185,23-185,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(185,23-185,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(185,23-185,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.Int8.fsti(33,16-33,23); use=FStar.Int.Cast.fst(185,26-185,54)
              (= (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(185,23-185,54)
             (and
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(185,35-185,54)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(185,35-185,54)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.Cast.fst(185,35-185,54)
                (FStar.Int.size
                 (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(185,23-185,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int.int_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(185,23-185,54)
                  (= @x3 (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.Int8.fsti(33,14-33,15); use=FStar.Int.Cast.fst(185,23-185,54)
                  (= (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(185,26-185,34)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.Int8.t Dummy_value))
                     ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int.Cast.fst(185,26-185,34)
                     (=
                      (FStar.Int8.v @x4)
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(183,36-185,54); use=FStar.Int.Cast.fst(185,23-185,54)
                     (=
                      (FStar.Int8.int_to_t
                       (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(183,45-183,74); use=FStar.Int.Cast.fst(185,23-185,54)
                    (or
                     label_4
                     ;; def=FStar.Int.Cast.fst(183,45-183,74); use=FStar.Int.Cast.fst(185,23-185,54)
                     (=
                      (FStar.Int8.v
                       (FStar.Int8.int_to_t
                        (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (FStar.Int.Cast.op_At_Percent (FStar.UInt64.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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

; QUERY ID: (FStar.Int.Cast.uint64_to_int8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(189,0-189,71); use=FStar.Int.Cast.fst(189,0-189,71)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(189,22-189,71); use=FStar.Int.Cast.fst(189,22-189,71)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(189,62-189,69)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(189,62-189,69)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(189,62-189,69)
          (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int8.v x % Prims.pow2 64 == any_result ==>
;           FStar.UInt.size (FStar.Int8.v x % Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.UInt.uint_t 64).
;               return_val == FStar.Int8.v x % Prims.pow2 64 ==>
;               FStar.Int8.v x % Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v pure_result = FStar.Int8.v x % Prims.pow2 64 ==>
;                   FStar.UInt64.uint_to_t (FStar.Int8.v x % Prims.pow2 64) == pure_result ==>
;                   FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.Int8.v x % Prims.pow2 64)) =
;                   FStar.Int8.v x % Prims.pow2 64))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_uint64’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(190,23-190,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(190,47-190,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(190,47-190,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(190,47-190,54)
         (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(190,23-190,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(190,23-190,55)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(190,23-190,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.Int.Cast.fst(190,27-190,55)
              (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(190,23-190,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(190,37-190,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(190,37-190,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(190,37-190,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(190,23-190,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(190,23-190,55)
                  (= @x3 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.Int.Cast.fst(190,23-190,55)
                  (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(190,27-190,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt64.t Dummy_value))
                     ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(190,27-190,36)
                     (=
                      (FStar.UInt64.v @x4)
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(189,34-190,55); use=FStar.Int.Cast.fst(190,23-190,55)
                     (=
                      (FStar.UInt64.uint_to_t
                       (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(189,43-189,69); use=FStar.Int.Cast.fst(190,23-190,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(189,43-189,69); use=FStar.Int.Cast.fst(190,23-190,55)
                     (=
                      (FStar.UInt64.v
                       (FStar.UInt64.uint_to_t
                        (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 64))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int8_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(192,0-192,71); use=FStar.Int.Cast.fst(192,0-192,71)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(192,22-192,71); use=FStar.Int.Cast.fst(192,22-192,71)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(192,62-192,69)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(192,62-192,69)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(192,62-192,69)
          (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int8.v x % Prims.pow2 32 == any_result ==>
;           FStar.UInt.size (FStar.Int8.v x % Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.UInt.uint_t 32).
;               return_val == FStar.Int8.v x % Prims.pow2 32 ==>
;               FStar.Int8.v x % Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = FStar.Int8.v x % Prims.pow2 32 ==>
;                   FStar.UInt32.uint_to_t (FStar.Int8.v x % Prims.pow2 32) == pure_result ==>
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Int8.v x % Prims.pow2 32)) =
;                   FStar.Int8.v x % Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_uint32’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(193,23-193,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(193,47-193,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(193,47-193,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(193,47-193,54)
         (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(193,23-193,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(193,23-193,55)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(193,23-193,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Int.Cast.fst(193,27-193,55)
              (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(193,23-193,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(193,37-193,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(193,37-193,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(193,37-193,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(193,23-193,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(193,23-193,55)
                  (= @x3 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Int.Cast.fst(193,23-193,55)
                  (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(193,27-193,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(193,27-193,36)
                     (=
                      (FStar.UInt32.v @x4)
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(192,34-193,55); use=FStar.Int.Cast.fst(193,23-193,55)
                     (=
                      (FStar.UInt32.uint_to_t
                       (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(192,43-192,69); use=FStar.Int.Cast.fst(193,23-193,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(192,43-192,69); use=FStar.Int.Cast.fst(193,23-193,55)
                     (=
                      (FStar.UInt32.v
                       (FStar.UInt32.uint_to_t
                        (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int8_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(195,0-195,71); use=FStar.Int.Cast.fst(195,0-195,71)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(195,22-195,71); use=FStar.Int.Cast.fst(195,22-195,71)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(195,62-195,69)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(195,62-195,69)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(195,62-195,69)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int8.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.Int8.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.Int8.v x % Prims.pow2 16 ==>
;               FStar.Int8.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.Int8.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.Int8.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.Int8.v x % Prims.pow2 16)) =
;                   FStar.Int8.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_uint16’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(196,23-196,55)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(196,47-196,54)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(196,47-196,54)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(196,47-196,54)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(196,23-196,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(196,23-196,55)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(196,23-196,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(196,27-196,55)
              (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(196,23-196,55)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(196,37-196,55)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(196,37-196,55)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(196,37-196,55)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(196,23-196,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(196,23-196,55)
                  (= @x3 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(196,23-196,55)
                  (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(196,27-196,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(196,27-196,36)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(195,34-196,55); use=FStar.Int.Cast.fst(196,23-196,55)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(195,43-195,69); use=FStar.Int.Cast.fst(196,23-196,55)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(195,43-195,69); use=FStar.Int.Cast.fst(196,23-196,55)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int8_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int8_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(198,0-198,70); use=FStar.Int.Cast.fst(198,0-198,70)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(198,22-198,70); use=FStar.Int.Cast.fst(198,22-198,70)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(198,62-198,68)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(198,62-198,68)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(198,62-198,68)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int8_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int8.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int8.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.Int8.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.Int8.v x % Prims.pow2 8 ==>
;               FStar.Int8.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.Int8.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.Int8.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.Int8.v x % Prims.pow2 8)) =
;                   FStar.Int8.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int8_to_uint8’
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
      (HasType @x0 (FStar.Int8.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(199,22-199,52)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(199,45-199,51)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(199,45-199,51)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(199,45-199,51)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(199,22-199,52)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(199,22-199,52)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(199,22-199,52)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(199,25-199,52)
              (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(199,22-199,52)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(199,35-199,52)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(199,35-199,52)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(199,35-199,52)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(199,22-199,52)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(199,22-199,52)
                  (= @x3 (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(199,22-199,52)
                  (= (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(199,25-199,34)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(199,25-199,34)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(198,34-199,52); use=FStar.Int.Cast.fst(199,22-199,52)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(198,43-198,68); use=FStar.Int.Cast.fst(199,22-199,52)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(198,43-198,68); use=FStar.Int.Cast.fst(199,22-199,52)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.Int8.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int8_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(201,0-201,74); use=FStar.Int.Cast.fst(201,0-201,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(201,23-201,74); use=FStar.Int.Cast.fst(201,23-201,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(201,65-201,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(201,65-201,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(201,65-201,72)
          (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x % Prims.pow2 64 == any_result ==>
;           FStar.UInt.size (FStar.Int16.v x % Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.UInt.uint_t 64).
;               return_val == FStar.Int16.v x % Prims.pow2 64 ==>
;               FStar.Int16.v x % Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v pure_result = FStar.Int16.v x % Prims.pow2 64 ==>
;                   FStar.UInt64.uint_to_t (FStar.Int16.v x % Prims.pow2 64) == pure_result ==>
;                   FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.Int16.v x % Prims.pow2 64)) =
;                   FStar.Int16.v x % Prims.pow2 64))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_uint64’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(202,24-202,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(202,49-202,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(202,49-202,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(202,49-202,56)
         (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(202,24-202,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(202,24-202,57)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(202,24-202,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.Int.Cast.fst(202,28-202,57)
              (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(202,24-202,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(202,38-202,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(202,38-202,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(202,38-202,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(202,24-202,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(202,24-202,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.Int.Cast.fst(202,24-202,57)
                  (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(202,28-202,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt64.t Dummy_value))
                     ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(202,28-202,37)
                     (=
                      (FStar.UInt64.v @x4)
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(201,36-202,57); use=FStar.Int.Cast.fst(202,24-202,57)
                     (=
                      (FStar.UInt64.uint_to_t
                       (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(201,45-201,72); use=FStar.Int.Cast.fst(202,24-202,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(201,45-201,72); use=FStar.Int.Cast.fst(202,24-202,57)
                     (=
                      (FStar.UInt64.v
                       (FStar.UInt64.uint_to_t
                        (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 64))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int16_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(204,0-204,74); use=FStar.Int.Cast.fst(204,0-204,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(204,23-204,74); use=FStar.Int.Cast.fst(204,23-204,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(204,65-204,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(204,65-204,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(204,65-204,72)
          (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x % Prims.pow2 32 == any_result ==>
;           FStar.UInt.size (FStar.Int16.v x % Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.UInt.uint_t 32).
;               return_val == FStar.Int16.v x % Prims.pow2 32 ==>
;               FStar.Int16.v x % Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = FStar.Int16.v x % Prims.pow2 32 ==>
;                   FStar.UInt32.uint_to_t (FStar.Int16.v x % Prims.pow2 32) == pure_result ==>
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Int16.v x % Prims.pow2 32)) =
;                   FStar.Int16.v x % Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_uint32’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(205,24-205,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(205,49-205,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(205,49-205,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(205,49-205,56)
         (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(205,24-205,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(205,24-205,57)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(205,24-205,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Int.Cast.fst(205,28-205,57)
              (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(205,24-205,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(205,38-205,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(205,38-205,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(205,38-205,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(205,24-205,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(205,24-205,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Int.Cast.fst(205,24-205,57)
                  (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(205,28-205,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(205,28-205,37)
                     (=
                      (FStar.UInt32.v @x4)
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(204,36-205,57); use=FStar.Int.Cast.fst(205,24-205,57)
                     (=
                      (FStar.UInt32.uint_to_t
                       (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(204,45-204,72); use=FStar.Int.Cast.fst(205,24-205,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(204,45-204,72); use=FStar.Int.Cast.fst(205,24-205,57)
                     (=
                      (FStar.UInt32.v
                       (FStar.UInt32.uint_to_t
                        (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int16_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(207,0-207,74); use=FStar.Int.Cast.fst(207,0-207,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(207,23-207,74); use=FStar.Int.Cast.fst(207,23-207,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(207,65-207,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(207,65-207,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(207,65-207,72)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.Int16.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.Int16.v x % Prims.pow2 16 ==>
;               FStar.Int16.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.Int16.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.Int16.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.Int16.v x % Prims.pow2 16)) =
;                   FStar.Int16.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_uint16’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(208,24-208,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(208,49-208,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(208,49-208,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(208,49-208,56)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(208,24-208,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(208,24-208,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(208,24-208,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(208,28-208,57)
              (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(208,24-208,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(208,38-208,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(208,38-208,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(208,38-208,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(208,24-208,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(208,24-208,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(208,24-208,57)
                  (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(208,28-208,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(208,28-208,37)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(207,36-208,57); use=FStar.Int.Cast.fst(208,24-208,57)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(207,45-207,72); use=FStar.Int.Cast.fst(208,24-208,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(207,45-207,72); use=FStar.Int.Cast.fst(208,24-208,57)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int16_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int16_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(210,0-210,73); use=FStar.Int.Cast.fst(210,0-210,73)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(210,23-210,73); use=FStar.Int.Cast.fst(210,23-210,73)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(210,65-210,71)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(210,65-210,71)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(210,65-210,71)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int16_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int16.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.Int16.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.Int16.v x % Prims.pow2 8 ==>
;               FStar.Int16.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.Int16.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.Int16.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.Int16.v x % Prims.pow2 8)) =
;                   FStar.Int16.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int16_to_uint8’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(211,23-211,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(211,47-211,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(211,47-211,53)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(211,47-211,53)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(211,23-211,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(211,23-211,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(211,23-211,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(211,26-211,54)
              (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(211,23-211,54)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(211,36-211,54)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(211,36-211,54)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(211,36-211,54)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(211,23-211,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(211,23-211,54)
                  (= @x3 (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(211,23-211,54)
                  (= (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(211,26-211,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(211,26-211,35)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(210,36-211,54); use=FStar.Int.Cast.fst(211,23-211,54)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(210,45-210,71); use=FStar.Int.Cast.fst(211,23-211,54)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(210,45-210,71); use=FStar.Int.Cast.fst(211,23-211,54)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.Int16.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int16_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(213,0-213,74); use=FStar.Int.Cast.fst(213,0-213,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(213,23-213,74); use=FStar.Int.Cast.fst(213,23-213,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(213,65-213,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(213,65-213,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(213,65-213,72)
          (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x % Prims.pow2 64 == any_result ==>
;           FStar.UInt.size (FStar.Int32.v x % Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.UInt.uint_t 64).
;               return_val == FStar.Int32.v x % Prims.pow2 64 ==>
;               FStar.Int32.v x % Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v pure_result = FStar.Int32.v x % Prims.pow2 64 ==>
;                   FStar.UInt64.uint_to_t (FStar.Int32.v x % Prims.pow2 64) == pure_result ==>
;                   FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.Int32.v x % Prims.pow2 64)) =
;                   FStar.Int32.v x % Prims.pow2 64))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_uint64’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(214,24-214,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(214,49-214,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(214,49-214,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(214,49-214,56)
         (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(214,24-214,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(214,24-214,57)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(214,24-214,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.Int.Cast.fst(214,28-214,57)
              (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(214,24-214,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(214,38-214,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(214,38-214,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(214,38-214,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(214,24-214,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(214,24-214,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.Int.Cast.fst(214,24-214,57)
                  (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(214,28-214,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt64.t Dummy_value))
                     ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(214,28-214,37)
                     (=
                      (FStar.UInt64.v @x4)
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(213,36-214,57); use=FStar.Int.Cast.fst(214,24-214,57)
                     (=
                      (FStar.UInt64.uint_to_t
                       (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(213,45-213,72); use=FStar.Int.Cast.fst(214,24-214,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(213,45-213,72); use=FStar.Int.Cast.fst(214,24-214,57)
                     (=
                      (FStar.UInt64.v
                       (FStar.UInt64.uint_to_t
                        (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 64))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int32_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(216,0-216,74); use=FStar.Int.Cast.fst(216,0-216,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(216,23-216,74); use=FStar.Int.Cast.fst(216,23-216,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(216,65-216,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(216,65-216,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(216,65-216,72)
          (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x % Prims.pow2 32 == any_result ==>
;           FStar.UInt.size (FStar.Int32.v x % Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.UInt.uint_t 32).
;               return_val == FStar.Int32.v x % Prims.pow2 32 ==>
;               FStar.Int32.v x % Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = FStar.Int32.v x % Prims.pow2 32 ==>
;                   FStar.UInt32.uint_to_t (FStar.Int32.v x % Prims.pow2 32) == pure_result ==>
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Int32.v x % Prims.pow2 32)) =
;                   FStar.Int32.v x % Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_uint32’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(217,24-217,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(217,49-217,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(217,49-217,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(217,49-217,56)
         (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(217,24-217,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(217,24-217,57)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(217,24-217,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Int.Cast.fst(217,28-217,57)
              (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(217,24-217,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(217,38-217,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(217,38-217,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(217,38-217,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(217,24-217,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(217,24-217,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Int.Cast.fst(217,24-217,57)
                  (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(217,28-217,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(217,28-217,37)
                     (=
                      (FStar.UInt32.v @x4)
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(216,36-217,57); use=FStar.Int.Cast.fst(217,24-217,57)
                     (=
                      (FStar.UInt32.uint_to_t
                       (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(216,45-216,72); use=FStar.Int.Cast.fst(217,24-217,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(216,45-216,72); use=FStar.Int.Cast.fst(217,24-217,57)
                     (=
                      (FStar.UInt32.v
                       (FStar.UInt32.uint_to_t
                        (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int32_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(219,0-219,74); use=FStar.Int.Cast.fst(219,0-219,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(219,23-219,74); use=FStar.Int.Cast.fst(219,23-219,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(219,65-219,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(219,65-219,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(219,65-219,72)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.Int32.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.Int32.v x % Prims.pow2 16 ==>
;               FStar.Int32.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.Int32.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.Int32.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.Int32.v x % Prims.pow2 16)) =
;                   FStar.Int32.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_uint16’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(220,24-220,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(220,49-220,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(220,49-220,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(220,49-220,56)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(220,24-220,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(220,24-220,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(220,24-220,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(220,28-220,57)
              (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(220,24-220,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(220,38-220,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(220,38-220,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(220,38-220,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(220,24-220,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(220,24-220,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(220,24-220,57)
                  (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(220,28-220,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(220,28-220,37)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(219,36-220,57); use=FStar.Int.Cast.fst(220,24-220,57)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(219,45-219,72); use=FStar.Int.Cast.fst(220,24-220,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(219,45-219,72); use=FStar.Int.Cast.fst(220,24-220,57)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int32_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int32_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(222,0-222,73); use=FStar.Int.Cast.fst(222,0-222,73)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(222,23-222,73); use=FStar.Int.Cast.fst(222,23-222,73)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(222,65-222,71)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(222,65-222,71)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(222,65-222,71)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int32_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int32.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int32.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.Int32.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.Int32.v x % Prims.pow2 8 ==>
;               FStar.Int32.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.Int32.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.Int32.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.Int32.v x % Prims.pow2 8)) =
;                   FStar.Int32.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int32_to_uint8’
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
      (HasType @x0 (FStar.Int32.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(223,23-223,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(223,47-223,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(223,47-223,53)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(223,47-223,53)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(223,23-223,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(223,23-223,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(223,23-223,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(223,26-223,54)
              (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(223,23-223,54)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(223,36-223,54)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(223,36-223,54)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(223,36-223,54)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(223,23-223,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(223,23-223,54)
                  (= @x3 (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(223,23-223,54)
                  (= (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(223,26-223,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(223,26-223,35)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(222,36-223,54); use=FStar.Int.Cast.fst(223,23-223,54)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(222,45-222,71); use=FStar.Int.Cast.fst(223,23-223,54)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(222,45-222,71); use=FStar.Int.Cast.fst(223,23-223,54)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.Int32.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int32_to_uint8, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt64.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_uint64’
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
   ;; def=FStar.Int.Cast.fst(225,0-225,74); use=FStar.Int.Cast.fst(225,0-225,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(225,23-225,74); use=FStar.Int.Cast.fst(225,23-225,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(225,65-225,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(225,65-225,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(225,65-225,72)
          (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_uint64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x % Prims.pow2 64 == any_result ==>
;           FStar.UInt.size (FStar.Int64.v x % Prims.pow2 64) 64 /\
;           (forall (return_val: FStar.UInt.uint_t 64).
;               return_val == FStar.Int64.v x % Prims.pow2 64 ==>
;               FStar.Int64.v x % Prims.pow2 64 == return_val ==>
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v pure_result = FStar.Int64.v x % Prims.pow2 64 ==>
;                   FStar.UInt64.uint_to_t (FStar.Int64.v x % Prims.pow2 64) == pure_result ==>
;                   FStar.UInt64.v (FStar.UInt64.uint_to_t (FStar.Int64.v x % Prims.pow2 64)) =
;                   FStar.Int64.v x % Prims.pow2 64))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_uint64’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(226,24-226,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(226,49-226,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(226,49-226,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(226,49-226,56)
         (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(226,24-226,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(226,24-226,57)
           (= @x1 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(226,24-226,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.Int.Cast.fst(226,28-226,57)
              (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(226,24-226,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(226,38-226,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(226,38-226,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(226,38-226,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64)))
                 (BoxInt 64))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(226,24-226,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(226,24-226,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))))
                  ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.Int.Cast.fst(226,24-226,57)
                  (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(226,28-226,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt64.t Dummy_value))
                     ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.Int.Cast.fst(226,28-226,37)
                     (=
                      (FStar.UInt64.v @x4)
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))))
                     ;; def=FStar.Int.Cast.fst(225,36-226,57); use=FStar.Int.Cast.fst(226,24-226,57)
                     (=
                      (FStar.UInt64.uint_to_t
                       (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(225,45-225,72); use=FStar.Int.Cast.fst(226,24-226,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(225,45-225,72); use=FStar.Int.Cast.fst(226,24-226,57)
                     (=
                      (FStar.UInt64.v
                       (FStar.UInt64.uint_to_t
                        (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64)))))
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int64_to_uint64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_uint32’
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
   ;; def=FStar.Int.Cast.fst(228,0-228,74); use=FStar.Int.Cast.fst(228,0-228,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(228,23-228,74); use=FStar.Int.Cast.fst(228,23-228,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt32.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(228,65-228,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(228,65-228,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(228,65-228,72)
          (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_uint32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 32 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x % Prims.pow2 32 == any_result ==>
;           FStar.UInt.size (FStar.Int64.v x % Prims.pow2 32) 32 /\
;           (forall (return_val: FStar.UInt.uint_t 32).
;               return_val == FStar.Int64.v x % Prims.pow2 32 ==>
;               FStar.Int64.v x % Prims.pow2 32 == return_val ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = FStar.Int64.v x % Prims.pow2 32 ==>
;                   FStar.UInt32.uint_to_t (FStar.Int64.v x % Prims.pow2 32) == pure_result ==>
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Int64.v x % Prims.pow2 32)) =
;                   FStar.Int64.v x % Prims.pow2 32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_uint32’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(229,24-229,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(229,49-229,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(229,49-229,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(229,49-229,56)
         (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(229,24-229,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(229,24-229,57)
           (= @x1 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(229,24-229,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Int.Cast.fst(229,28-229,57)
              (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(229,24-229,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(229,38-229,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(229,38-229,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(229,38-229,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32)))
                 (BoxInt 32))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(229,24-229,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 32)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(229,24-229,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Int.Cast.fst(229,24-229,57)
                  (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(229,28-229,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int.Cast.fst(229,28-229,37)
                     (=
                      (FStar.UInt32.v @x4)
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                     ;; def=FStar.Int.Cast.fst(228,36-229,57); use=FStar.Int.Cast.fst(229,24-229,57)
                     (=
                      (FStar.UInt32.uint_to_t
                       (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(228,45-228,72); use=FStar.Int.Cast.fst(229,24-229,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(228,45-228,72); use=FStar.Int.Cast.fst(229,24-229,57)
                     (=
                      (FStar.UInt32.v
                       (FStar.UInt32.uint_to_t
                        (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 32))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int64_to_uint32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt16.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_uint16’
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
   ;; def=FStar.Int.Cast.fst(231,0-231,74); use=FStar.Int.Cast.fst(231,0-231,74)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(231,23-231,74); use=FStar.Int.Cast.fst(231,23-231,74)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt16.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(231,65-231,72)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(231,65-231,72)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(231,65-231,72)
          (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_uint16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 16 > 0 ==> Prims.pow2 16 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 16 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x % Prims.pow2 16 == any_result ==>
;           FStar.UInt.size (FStar.Int64.v x % Prims.pow2 16) 16 /\
;           (forall (return_val: FStar.UInt.uint_t 16).
;               return_val == FStar.Int64.v x % Prims.pow2 16 ==>
;               FStar.Int64.v x % Prims.pow2 16 == return_val ==>
;               (forall (pure_result: FStar.UInt16.t).
;                   FStar.UInt16.v pure_result = FStar.Int64.v x % Prims.pow2 16 ==>
;                   FStar.UInt16.uint_to_t (FStar.Int64.v x % Prims.pow2 16) == pure_result ==>
;                   FStar.UInt16.v (FStar.UInt16.uint_to_t (FStar.Int64.v x % Prims.pow2 16)) =
;                   FStar.Int64.v x % Prims.pow2 16))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_uint16’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(232,24-232,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(232,49-232,56)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(232,49-232,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(232,49-232,56)
         (not (= (Prims.pow2 (BoxInt 16)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(232,24-232,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(232,24-232,57)
           (= @x1 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(232,24-232,57)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt16.fsti(57,17-57,25); use=FStar.Int.Cast.fst(232,28-232,57)
              (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(232,24-232,57)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(232,38-232,57)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(232,38-232,57)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(232,38-232,57)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16)))
                 (BoxInt 16))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(232,24-232,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 16)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(232,24-232,57)
                  (= @x3 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                  ;; def=FStar.UInt16.fsti(57,15-57,16); use=FStar.Int.Cast.fst(232,24-232,57)
                  (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(232,28-232,37)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt16.t Dummy_value))
                     ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.Int.Cast.fst(232,28-232,37)
                     (=
                      (FStar.UInt16.v @x4)
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                     ;; def=FStar.Int.Cast.fst(231,36-232,57); use=FStar.Int.Cast.fst(232,24-232,57)
                     (=
                      (FStar.UInt16.uint_to_t
                       (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(231,45-231,72); use=FStar.Int.Cast.fst(232,24-232,57)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(231,45-231,72); use=FStar.Int.Cast.fst(232,24-232,57)
                     (=
                      (FStar.UInt16.v
                       (FStar.UInt16.uint_to_t
                        (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16)))))
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 16))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int64_to_uint16, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int64.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.UInt8.t).
;     (* - Subtyping check failed\n  - Expected type Prims.nonzero got type Prims.pos *)
;     Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.Cast.int64_to_uint8’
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
   ;; def=FStar.Int.Cast.fst(234,0-234,73); use=FStar.Int.Cast.fst(234,0-234,73)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(234,23-234,73); use=FStar.Int.Cast.fst(234,23-234,73)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.UInt8.t Dummy_value))
          ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(234,65-234,71)
          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(234,65-234,71)
         (or
          label_1
          ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(234,65-234,71)
          (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.Cast.int64_to_uint8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int64.t).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 8 > 0 ==> Prims.pow2 8 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 8 ==>
;       (forall (any_result: Prims.int).
;           FStar.Int64.v x % Prims.pow2 8 == any_result ==>
;           FStar.UInt.size (FStar.Int64.v x % Prims.pow2 8) 8 /\
;           (forall (return_val: FStar.UInt.uint_t 8).
;               return_val == FStar.Int64.v x % Prims.pow2 8 ==>
;               FStar.Int64.v x % Prims.pow2 8 == return_val ==>
;               (forall (pure_result: FStar.UInt8.t).
;                   FStar.UInt8.v pure_result = FStar.Int64.v x % Prims.pow2 8 ==>
;                   FStar.UInt8.uint_to_t (FStar.Int64.v x % Prims.pow2 8) == pure_result ==>
;                   FStar.UInt8.v (FStar.UInt8.uint_to_t (FStar.Int64.v x % Prims.pow2 8)) =
;                   FStar.Int64.v x % Prims.pow2 8))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int64_to_uint8’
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
      (HasType @x0 (FStar.Int64.t Dummy_value))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(235,23-235,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.Cast.fst(235,47-235,53)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 8))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(235,47-235,53)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Int.Cast.fst(235,47-235,53)
         (not (= (Prims.pow2 (BoxInt 8)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(235,23-235,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(235,23-235,54)
           (= @x1 (Prims.pow2 (BoxInt 8))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.Cast.fst(235,23-235,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt8.fsti(57,17-57,25); use=FStar.Int.Cast.fst(235,26-235,54)
              (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.Cast.fst(235,23-235,54)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(235,36-235,54)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(235,36-235,54)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int.Cast.fst(235,36-235,54)
                (FStar.UInt.size
                 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8)))
                 (BoxInt 8))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.Cast.fst(235,23-235,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.UInt.uint_t (BoxInt 8)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.Cast.fst(235,23-235,54)
                  (= @x3 (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                  ;; def=FStar.UInt8.fsti(57,15-57,16); use=FStar.Int.Cast.fst(235,23-235,54)
                  (= (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))) @x3))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.Cast.fst(235,26-235,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt8.t Dummy_value))
                     ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.Int.Cast.fst(235,26-235,35)
                     (=
                      (FStar.UInt8.v @x4)
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                     ;; def=FStar.Int.Cast.fst(234,36-235,54); use=FStar.Int.Cast.fst(235,23-235,54)
                     (=
                      (FStar.UInt8.uint_to_t
                       (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))
                      @x4))
                    ;; def=FStar.Int.Cast.fst(234,45-234,71); use=FStar.Int.Cast.fst(235,23-235,54)
                    (or
                     label_3
                     ;; def=FStar.Int.Cast.fst(234,45-234,71); use=FStar.Int.Cast.fst(235,23-235,54)
                     (=
                      (FStar.UInt8.v
                       (FStar.UInt8.uint_to_t
                        (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8)))))
                      (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 8))))))
                   :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.Cast.int64_to_uint8, 2)
; STATUS: unsat
