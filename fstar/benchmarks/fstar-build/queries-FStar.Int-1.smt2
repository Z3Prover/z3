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

(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
(declare-fun Prims.abs (Term) Term)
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
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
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
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for Prims.abs
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (=
     (Prims.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((Prims.abs @x0))
    :qid equation_Prims.abs))
  :named equation_Prims.abs))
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
; haseq for Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))))
    :qid haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fst(24,4-24,15)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fst(24,4-24,15)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fst(24,4-24,15)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fst(24,4-24,15)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fst(24,4-24,15)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fst(24,4-24,15)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fst(24,4-24,15)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fst(24,4-24,15)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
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
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(131,40-131,46)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2)))
    :qid refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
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
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.abs @x0) Prims.int))
    :pattern ((Prims.abs @x0))
    :qid typing_Prims.abs))
  :named typing_Prims.abs))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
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
(declare-fun Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fst(36,4-36,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fst(36,4-36,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(137,34-137,47); use=FStar.Int.fst(36,4-36,12)
      (< (BoxInt_proj_0 (FStar.Int.min_int @x2)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2)))
    :qid refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; haseq for Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fst(36,4-36,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))))
    :qid haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))

; Encoding query formula : forall (n: Prims.pos)
;   (a: FStar.Int.int_t n {FStar.Int.min_int n < a})
;   (b: FStar.Int.int_t n {b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Int.size a n /\
;     (forall (pure_result: Prims.unit). FStar.Int.size (a / b) n ==> p pure_result) ==>
;     Prims.abs a >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == Prims.abs a ==>
;         Prims.abs b > 0 /\
;         (forall (return_val: Prims.pos).
;             return_val == Prims.abs b ==>
;             (forall (pure_result: Prims.unit).
;                 Prims.abs a / Prims.abs b <= Prims.abs a ==> p pure_result)))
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
       (HasType @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))
       (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Int.fsti(138,18-138,28); use=FStar.Int.fst(37,2-37,49)
          (Valid
           ;; def=FStar.Int.fsti(138,18-138,28); use=FStar.Int.fst(37,2-37,49)
           (FStar.Int.size @x1 @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(37,2-37,49)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Int.fsti(138,39-138,55); use=FStar.Int.fst(37,2-37,49)
              (or
               label_2
               ;; def=FStar.Int.fsti(138,39-138,55); use=FStar.Int.fst(37,2-37,49)
               (Valid
                ;; def=FStar.Int.fsti(138,39-138,55); use=FStar.Int.fst(37,2-37,49)
                (FStar.Int.size (Prims.op_Division @x1 @x2) @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,2-37,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,2-37,49)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,2-37,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,2-37,49)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fst(37,2-37,49)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fst(37,34-37,41)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fst(37,34-37,41)
           (>= (BoxInt_proj_0 (Prims.abs @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fst(37,2-37,49)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fst(37,2-37,49)
              (= @x4 (Prims.abs @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fst(37,2-37,49)
             (and
              ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fst(37,42-37,49)
              (or
               label_4
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fst(37,42-37,49)
               (> (BoxInt_proj_0 (Prims.abs @x2)) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fst(37,2-37,49)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fst(37,2-37,49)
                  (= @x5 (Prims.abs @x2)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(37,17-37,33)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.Int.fst(37,17-37,33)
                     (<=
                      (BoxInt_proj_0 (Prims.op_Division (Prims.abs @x1) (Prims.abs @x2)))
                      (BoxInt_proj_0 (Prims.abs @x1))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,17-37,33)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(37,17-37,33)
                     (ApplyTT @x3 @x6)))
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

; QUERY ID: (FStar.Int.div_size, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.op_Slash_Subtraction (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
; Equation for FStar.Int.op_Slash_Subtraction
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_Slash_Subtraction @x0 @x1)
     (let
       ((@lb2
         (Prims.op_BarBar
          (Prims.op_AmpAmp
           (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
           (Prims.op_LessThan @x1 (BoxInt 0)))
          (Prims.op_AmpAmp
           (Prims.op_LessThan @x0 (BoxInt 0))
           (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Minus (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))
       (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid equation_FStar.Int.op_Slash_Subtraction))
  :named equation_FStar.Int.op_Slash_Subtraction))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
     (HasType (FStar.Int.op_Slash_Subtraction @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid typing_FStar.Int.op_Slash_Subtraction))
  :named typing_FStar.Int.op_Slash_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(140,18-140,44); use=FStar.Int.fsti(140,18-140,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(140,18-140,44); use=FStar.Int.fsti(140,18-140,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(140,29-140,42); use=FStar.Int.fsti(140,29-140,42)
      (< (BoxInt_proj_0 (FStar.Int.min_int @x2)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2)))
    :qid refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; haseq for Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(140,18-140,44); use=FStar.Int.fsti(140,18-140,44)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))))
    :qid haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))


; Encoding query formula : forall (n: Prims.pos)
;   (a: FStar.Int.int_t n {FStar.Int.min_int n < a})
;   (b: FStar.Int.int_t n {b <> 0}).
;   (forall (c: FStar.Int.int_t n). b <> 0 ==> FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;   FStar.Int.size a n /\
;   (forall (pure_result: Prims.unit).
;       FStar.Int.size (a / b) n ==>
;       (FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;       (forall (any_result: b: FStar.Int.int_t n {b <> 0}).
;           b == any_result ==>
;           (forall (any_result: Prims.int). a /- b == any_result ==> FStar.Int.size (a /- b) n)))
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
       (HasType @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))
       (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Int.fsti(141,10-142,12)
      (and
       ;; def=FStar.Int.fsti(142,4-143,10); use=FStar.Int.fsti(142,4-143,10)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.Int.int_t @x0))
           ;; def=FStar.Int.fsti(141,21-141,27); use=FStar.Int.fsti(142,4-143,10)
           (not (= @x2 (BoxInt 0)))
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(142,4-143,10)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(142,4-143,10)
            (FStar.Int.size @x2 @x0))
           ;; def=FStar.Int.fsti(140,56-140,62); use=FStar.Int.fsti(142,4-143,10)
           (not (= @x2 (BoxInt 0))))
          ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(141,37-141,38)
          (or
           label_1
           ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(142,4-143,10)
           (not (= @x2 (BoxInt 0)))))
         :qid @query.1))
       ;; def=FStar.Int.fsti(138,18-138,28); use=FStar.Int.fsti(142,4-142,12)
       (or
        label_2
        ;; def=FStar.Int.fsti(138,18-138,28); use=FStar.Int.fsti(142,4-142,12)
        (Valid
         ;; def=FStar.Int.fsti(138,18-138,28); use=FStar.Int.fsti(142,4-142,12)
         (FStar.Int.size @x1 @x0)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(142,4-142,12)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Int.fsti(138,39-138,55); use=FStar.Int.fsti(142,4-142,12)
           (Valid
            ;; def=FStar.Int.fsti(138,39-138,55); use=FStar.Int.fsti(142,4-142,12)
            (FStar.Int.size (Prims.op_Division @x1 @x2) @x0)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(142,4-143,10)
          (and
           (implies
            ;; def=FStar.Int.fsti(47,27-140,62); use=FStar.Int.fsti(143,9-143,10)
            (and
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(143,9-143,10)
             (Valid
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(143,9-143,10)
              (FStar.Int.size @x2 @x0))
             ;; def=FStar.Int.fsti(140,56-140,62); use=FStar.Int.fsti(143,9-143,10)
             (not (= @x2 (BoxInt 0))))
            ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(143,9-143,10)
            (or
             label_3
             ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(143,9-143,10)
             (not (= @x2 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(142,4-143,10)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))
               ;; def=FStar.Int.fsti(52,34-140,47); use=FStar.Int.fsti(142,4-143,10)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(142,4-143,10)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.Int.fsti(141,10-143,10); use=FStar.Int.fsti(142,4-143,10)
                  (= (FStar.Int.op_Slash_Subtraction @x1 @x2) @x5))
                 ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(143,4-143,10)
                 (or
                  label_4
                  ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(143,4-143,10)
                  (Valid
                   ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(143,4-143,10)
                   (FStar.Int.size (FStar.Int.op_Slash_Subtraction @x1 @x2) @x0))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.udiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n {b <> 0}).
;   (* - Could not prove post-condition *)
;   (FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: FStar.Int.int_t n {b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a /- b == any_result ==>
;           (forall (any_result: Prims.int).
;               a /- b * b == any_result ==>
;               (forall (any_result: Prims.int).
;                   a - a /- b * b == any_result ==> FStar.Int.size (a - a /- b * b) n))))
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(148,2-148,20)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-147,46); use=FStar.Int.fsti(148,13-148,14)
        (and
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(148,13-148,14)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(148,13-148,14)
          (FStar.Int.size @x2 @x0))
         ;; def=FStar.Int.fsti(147,40-147,46); use=FStar.Int.fsti(148,13-148,14)
         (not (= @x2 (BoxInt 0))))
        ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(148,13-148,14)
        (or
         label_1
         ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(148,13-148,14)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(148,2-148,20)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))
           ;; def=FStar.Int.fsti(52,34-147,31); use=FStar.Int.fsti(148,2-148,20)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(148,2-148,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Int.fsti(148,2-148,20); use=FStar.Int.fsti(148,2-148,20)
              (= (FStar.Int.op_Slash_Subtraction @x1 @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(148,2-148,20)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.Int.fsti(148,2-148,20); use=FStar.Int.fsti(148,2-148,20)
                 (= (Prims.op_Star (FStar.Int.op_Slash_Subtraction @x1 @x2) @x2) @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(148,2-148,20)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.int)
                    ;; def=FStar.Int.fsti(147,55-148,20); use=FStar.Int.fsti(148,2-148,20)
                    (=
                     (Prims.op_Subtraction
                      @x1
                      (Prims.op_Star (FStar.Int.op_Slash_Subtraction @x1 @x2) @x2))
                     @x6))
                   ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(148,2-148,20)
                   (or
                    label_2
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(148,2-148,20)
                    (Valid
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(148,2-148,20)
                     (FStar.Int.size
                      (Prims.op_Subtraction
                       @x1
                       (Prims.op_Star (FStar.Int.op_Slash_Subtraction @x1 @x2) @x2))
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

; QUERY ID: (FStar.Int.mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.Int.int_t n)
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(151,48-151,49)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(151,48-151,49)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(151,48-151,49)
        (Prims.hasEq U_zero (FStar.Int.int_t @x0)))))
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

; QUERY ID: (FStar.Int.eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.Int.int_t n)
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(152,48-152,49)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(152,48-152,49)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int.fsti(152,48-152,49)
        (Prims.hasEq U_zero (FStar.Int.int_t @x0)))))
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

; QUERY ID: (FStar.Int.ne, 1)
; STATUS: unsat
