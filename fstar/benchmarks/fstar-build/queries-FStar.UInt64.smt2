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

(push) ;; push{1
(push) ;; push{2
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
(push) ;; push{3
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: FStar.UInt.uint_t 64).
;   (* - Failed to prove that the type\n    ‘FStar.UInt64.t’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;   Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.UInt64.t’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fst(24,0-25,23); use=FStar.UInt64.fst(24,0-25,23)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=FStar.UInt64.fst(24,0-25,23); use=FStar.UInt64.fst(25,10-25,18)
      (or
       label_1
       ;; def=FStar.UInt64.fst(24,0-25,23); use=FStar.UInt64.fst(24,0-25,23)
       (Valid
        ;; def=FStar.UInt64.fst(24,0-25,23); use=FStar.UInt64.fst(24,0-25,23)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
; Constructor
(declare-fun FStar.UInt64.Mk (Term) Term)
; Projector
(declare-fun FStar.UInt64.Mk_@v (Term) Term)
; Constructor
(declare-fun FStar.UInt64.t () Term)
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
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Discriminator definition
(define-fun is-FStar.UInt64.Mk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 (FStar.UInt64.Mk (FStar.UInt64.Mk_@v __@x0)))))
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
; Assumption: FStar.UInt64.t__uu___haseq
;;; Fact-ids: Name FStar.UInt64.t__uu___haseq; Namespace FStar.UInt64
(assert
 (! (Valid (Prims.hasEq U_zero FStar.UInt64.t)) :named assumption_FStar.UInt64.t__uu___haseq))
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
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,4-25,6); use=FStar.UInt64.fst(25,4-25,6)
  (forall ((@x0 Term))
   (! (= 130 (Term_constr_id (FStar.UInt64.Mk @x0)))
    :pattern ((FStar.UInt64.Mk @x0))
    :qid constructor_distinct_FStar.UInt64.Mk))
  :named constructor_distinct_FStar.UInt64.Mk))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! (= 124 (Term_constr_id FStar.UInt64.t)) :named constructor_distinct_FStar.UInt64.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,4-25,6); use=FStar.UInt64.fst(25,4-25,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt64.Mk @x1) FStar.UInt64.t)
     (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt64.Mk @x1) FStar.UInt64.t))
    :qid data_elim_FStar.UInt64.Mk))
  :named data_elim_FStar.UInt64.Mk))
; data constructor typing intro
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,4-25,6); use=FStar.UInt64.fst(25,4-25,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64)))
     (HasTypeFuel @u0 (FStar.UInt64.Mk @x1) FStar.UInt64.t))
    :pattern ((HasTypeFuel @u0 (FStar.UInt64.Mk @x1) FStar.UInt64.t))
    :qid data_typing_intro_FStar.UInt64.Mk@tok))
  :named data_typing_intro_FStar.UInt64.Mk@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(24,5-24,6); use=FStar.UInt64.fst(24,5-24,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt64.t) (is-FStar.UInt64.Mk @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt64.t))
    :qid fuel_guarded_inversion_FStar.UInt64.t))
  :named fuel_guarded_inversion_FStar.UInt64.t))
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
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! (HasType FStar.UInt64.t Prims.eqtype) :named kinding_FStar.UInt64.t@tok))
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
; Projection inverse
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,4-25,6); use=FStar.UInt64.fst(25,4-25,6)
  (forall ((@x0 Term))
   (! (= (FStar.UInt64.Mk_@v (FStar.UInt64.Mk @x0)) @x0)
    :pattern ((FStar.UInt64.Mk @x0))
    :qid projection_inverse_FStar.UInt64.Mk_@v))
  :named projection_inverse_FStar.UInt64.Mk_@v))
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
; subterm ordering
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64; Name FStar.UInt64.Mk; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,4-25,6); use=FStar.UInt64.fst(25,4-25,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt64.Mk @x1) FStar.UInt64.t)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.UInt64.Mk @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt64.Mk @x1) FStar.UInt64.t))
    :qid subterm_ordering_FStar.UInt64.Mk))
  :named subterm_ordering_FStar.UInt64.Mk))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt.uint_t 64) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.uint_to_t’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(57,0-59,30); use=FStar.UInt64.fsti(57,0-59,30)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt.uint_t (BoxInt 64))) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(59,21-59,22)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(57,17-57,35)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(57,17-57,35)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.uint_to_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt64.__proj__Mk__item__v (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for FStar.UInt64.v
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(27,4-27,5); use=FStar.UInt64.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (FStar.UInt64.v @x0) (FStar.UInt64.__proj__Mk__item__v @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid equation_FStar.UInt64.v))
  :named equation_FStar.UInt64.v))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Projector equation
;;; Fact-ids: Name FStar.UInt64.__proj__Mk__item__v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,8-25,9); use=FStar.UInt64.fst(25,8-25,9)
  (forall ((@x0 Term))
   (! (= (FStar.UInt64.__proj__Mk__item__v @x0) (FStar.UInt64.Mk_@v @x0))
    :pattern ((FStar.UInt64.__proj__Mk__item__v @x0))
    :qid proj_equation_FStar.UInt64.Mk_@v))
  :named proj_equation_FStar.UInt64.Mk_@v))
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
;;; Fact-ids: Name FStar.UInt64.__proj__Mk__item__v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(25,8-25,9); use=FStar.UInt64.fst(25,8-25,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt64.t)
     (HasType (FStar.UInt64.__proj__Mk__item__v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.__proj__Mk__item__v @x0))
    :qid typing_FStar.UInt64.__proj__Mk__item__v))
  :named typing_FStar.UInt64.__proj__Mk__item__v))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(27,4-27,5); use=FStar.UInt64.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt64.t)
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt.uint_t 64).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t). FStar.UInt64.v pure_result = x ==> p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t). return_val == FStar.UInt64.Mk x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint_to_t’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(30,18-30,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fst(30,18-30,22)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fst(30,18-30,22)
               (= (FStar.UInt64.v @x2) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(30,18-30,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(30,18-30,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(30,18-30,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(30,18-30,22)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x2 (FStar.UInt64.Mk @x0)))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.UInt64.uint_to_t, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_689af9466f50f143e51c7e8270f2cee2 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_689af9466f50f143e51c7e8270f2cee2
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fst(30,4-30,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x0)))
     (Valid (Prims.hasEq U_zero FStar.UInt64.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x0))))
    :qid haseqTm_refine_689af9466f50f143e51c7e8270f2cee2))
  :named haseqTm_refine_689af9466f50f143e51c7e8270f2cee2))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fst(30,4-30,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.UInt64.t)
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fst(30,4-30,13)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x2)))
    :qid refinement_interpretation_Tm_refine_689af9466f50f143e51c7e8270f2cee2))
  :named refinement_interpretation_Tm_refine_689af9466f50f143e51c7e8270f2cee2))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fst(30,4-30,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_689af9466f50f143e51c7e8270f2cee2))
  :named refinement_kinding_Tm_refine_689af9466f50f143e51c7e8270f2cee2))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fst(30,4-30,13); use=FStar.UInt64.fst(30,4-30,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_689af9466f50f143e51c7e8270f2cee2 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.uint_to_t (FStar.UInt64.v _) == _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uv_inv’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 FStar.UInt64.t)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(32,15-32,17)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fst(32,15-32,17)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fst(32,15-32,17)
               (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(32,15-32,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(32,15-32,17)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(32,15-32,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(32,15-32,17)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.UInt64.uv_inv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt64.t)
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fst(32,4-32,10)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.UInt.uint_t 64).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v (FStar.UInt64.uint_to_t _) == _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let vu_inv’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(34,15-34,17)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fst(34,15-34,17)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fst(34,15-34,17)
               (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(34,15-34,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(34,15-34,17)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(34,15-34,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(34,15-34,17)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.UInt64.vu_inv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fst(34,4-34,10)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.UInt64.t) (_: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.UInt64.v _ == FStar.UInt64.v _ /\
;     (forall (pure_result: Prims.unit). _ == _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let v_inj’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt64.fsti(73,12-73,26); use=FStar.UInt64.fst(36,16-36,18)
          (= (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(36,16-36,18)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt64.fsti(74,11-74,21); use=FStar.UInt64.fst(36,16-36,18)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(74,11-74,21); use=FStar.UInt64.fst(36,16-36,18)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(36,16-36,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(36,16-36,18)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(36,16-36,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(36,16-36,18)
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

; QUERY ID: (FStar.UInt64.v_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : FStar.UInt.size 0 64 /\
; (forall (any_result: Prims.int).
;     0 == any_result ==>
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v pure_result = 0 ==> FStar.UInt64.v pure_result = 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let zero’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(38,21-38,22)
    (or
     label_1
     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(38,21-38,22)
     (Valid
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(38,21-38,22)
      (FStar.UInt.size (BoxInt 0) (BoxInt 64))))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.UInt64.fsti(57,15-57,16)
        (= (BoxInt 0) @x0))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(38,11-38,20)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 FStar.UInt64.t)
           ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fst(38,11-38,20)
           (= (FStar.UInt64.v @x1) (BoxInt 0)))
          ;; def=FStar.UInt64.fsti(77,15-77,22); use=FStar.UInt64.fst(38,11-38,22)
          (or
           label_2
           ;; def=FStar.UInt64.fsti(77,15-77,22); use=FStar.UInt64.fst(38,11-38,22)
           (= (FStar.UInt64.v @x1) (BoxInt 0))))
         :qid @query.1)))
      :qid @query))))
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

; QUERY ID: (FStar.UInt64.zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : FStar.UInt.size 1 64 /\
; (forall (any_result: Prims.int).
;     1 == any_result ==>
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v pure_result = 1 ==> FStar.UInt64.v pure_result = 1))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let one’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(40,20-40,21)
    (or
     label_1
     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(40,20-40,21)
     (Valid
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fst(40,20-40,21)
      (FStar.UInt.size (BoxInt 1) (BoxInt 64))))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.UInt64.fsti(57,15-57,16)
        (= (BoxInt 1) @x0))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(40,10-40,19)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 FStar.UInt64.t)
           ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fst(40,10-40,19)
           (= (FStar.UInt64.v @x1) (BoxInt 1)))
          ;; def=FStar.UInt64.fsti(79,14-79,21); use=FStar.UInt64.fst(40,10-40,21)
          (or
           label_2
           ;; def=FStar.UInt64.fsti(79,14-79,21); use=FStar.UInt64.fst(40,10-40,21)
           (= (FStar.UInt64.v @x1) (BoxInt 1))))
         :qid @query.1)))
      :qid @query))))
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

; QUERY ID: (FStar.UInt64.one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.add (Term Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_22e8629663f0cb1c9de86e57e73778e3 (Term) Term)
; Equation for FStar.UInt.add
;;; Fact-ids: Name FStar.UInt.add; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(88,4-88,7); use=FStar.UInt.fsti(88,4-88,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.add @x0 @x1 @x2) (Prims.op_Addition @x1 @x2))
    :pattern ((FStar.UInt.add @x0 @x1 @x2))
    :qid equation_FStar.UInt.add))
  :named equation_FStar.UInt.add))
; haseq for Tm_refine_22e8629663f0cb1c9de86e57e73778e3
;;; Fact-ids: Name FStar.UInt.incr; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(67,38-67,48); use=FStar.UInt.fsti(67,38-67,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0))))
    :qid haseqTm_refine_22e8629663f0cb1c9de86e57e73778e3))
  :named haseqTm_refine_22e8629663f0cb1c9de86e57e73778e3))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.incr; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(67,38-67,48); use=FStar.UInt.fsti(67,38-67,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x2))
     (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x2)))
    :qid refinement_interpretation_Tm_refine_22e8629663f0cb1c9de86e57e73778e3))
  :named refinement_interpretation_Tm_refine_22e8629663f0cb1c9de86e57e73778e3))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.incr; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(67,38-67,48); use=FStar.UInt.fsti(67,38-67,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_22e8629663f0cb1c9de86e57e73778e3))
  :named refinement_kinding_Tm_refine_22e8629663f0cb1c9de86e57e73778e3))
; free var typing
;;; Fact-ids: Name FStar.UInt.add; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(88,4-88,7); use=FStar.UInt.fsti(88,4-88,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt.fsti(89,12-89,28)
      (Valid
       ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt.fsti(89,12-89,28)
       (FStar.UInt.size (Prims.op_Addition @x1 @x2) @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.add @x0 @x1 @x2) (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0)))
    :pattern ((FStar.UInt.add @x0 @x1 @x2))
    :qid typing_FStar.UInt.add))
  :named typing_FStar.UInt.add))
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     FStar.UInt.size (FStar.UInt64.v a + FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v a + FStar.UInt64.v b = FStar.UInt64.v pure_result ==> p pure_result) ==>
;     FStar.UInt.size (FStar.UInt64.v a + FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         FStar.UInt.add (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result == FStar.UInt64.Mk (FStar.UInt.add (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fst(42,14-42,34)
          (Valid
           ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fst(42,14-42,34)
           (FStar.UInt.size
            (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
            (BoxInt 64)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(42,14-42,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fst(42,14-42,34)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fst(42,14-42,34)
               (= (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(42,14-42,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(42,14-42,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(42,14-42,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(42,14-42,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt64.fst(42,18-42,21)
         (and
          ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt64.fst(42,18-42,21)
          (or
           label_3
           ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt64.fst(42,18-42,21)
           (Valid
            ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt64.fst(42,18-42,21)
            (FStar.UInt.size
             (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
             (BoxInt 64))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(42,18-42,21)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
              ;; def=FStar.UInt64.fst(25,8-42,34); use=FStar.UInt64.fst(42,14-42,34)
              (= (FStar.UInt.add (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(42,14-42,34)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 FStar.UInt64.t)
                 ;; def=FStar.UInt64.fst(42,14-42,34); use=FStar.UInt64.fst(42,14-42,34)
                 (=
                  @x4
                  (FStar.UInt64.Mk
                   (FStar.UInt.add (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
                ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt64.t)
                    ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                    (= @x5 @x4))
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (Valid
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (ApplyTT @x2 @x5)))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt64.add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.add_underspec (Term Term Term) Term)
(declare-fun Tm_refine_c7a9b50c1b5983f8171c03368a208e31 (Term Term Term) Term)
; haseq for Tm_refine_c7a9b50c1b5983f8171c03368a208e31
;;; Fact-ids: Name FStar.UInt.add_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(93,62-93,72); use=FStar.UInt.fsti(93,62-93,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x0 @x1 @x2))))
    :qid haseqTm_refine_c7a9b50c1b5983f8171c03368a208e31))
  :named haseqTm_refine_c7a9b50c1b5983f8171c03368a208e31))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.add_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(93,62-93,72); use=FStar.UInt.fsti(93,62-93,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(96,4-96,32); use=FStar.UInt.fsti(96,4-96,32)
      (implies
       ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt.fsti(96,4-96,18)
       (Valid
        ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt.fsti(96,4-96,18)
        (FStar.UInt.size (Prims.op_Addition @x2 @x3) @x4))
       ;; def=FStar.UInt.fsti(96,23-96,32); use=FStar.UInt.fsti(96,23-96,32)
       (= (Prims.op_Addition @x2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c7a9b50c1b5983f8171c03368a208e31))
  :named refinement_interpretation_Tm_refine_c7a9b50c1b5983f8171c03368a208e31))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.add_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(93,62-93,72); use=FStar.UInt.fsti(93,62-93,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c7a9b50c1b5983f8171c03368a208e31))
  :named refinement_kinding_Tm_refine_c7a9b50c1b5983f8171c03368a208e31))
; free var typing
;;; Fact-ids: Name FStar.UInt.add_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(93,4-93,17); use=FStar.UInt.fsti(93,4-93,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType
      (FStar.UInt.add_underspec @x0 @x1 @x2)
      (Tm_refine_c7a9b50c1b5983f8171c03368a208e31 @x1 @x2 @x0)))
    :pattern ((FStar.UInt.add_underspec @x0 @x1 @x2))
    :qid typing_FStar.UInt.add_underspec))
  :named typing_FStar.UInt.add_underspec))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         (FStar.UInt.size (FStar.UInt64.v a + FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a + FStar.UInt64.v b = FStar.UInt64.v pure_result) ==>
;         p pure_result) ==>
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         (FStar.UInt.size (FStar.UInt64.v a + FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a + FStar.UInt64.v b = pure_result) ==>
;         FStar.UInt.add_underspec (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result ==
;             FStar.UInt64.Mk (FStar.UInt.add_underspec (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_underspec’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(44,24-44,54)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              (implies
               ;; def=FStar.UInt64.fsti(98,4-98,22); use=FStar.UInt64.fst(44,24-44,54)
               (Valid
                ;; def=FStar.UInt64.fsti(98,4-98,22); use=FStar.UInt64.fst(44,24-44,54)
                (FStar.UInt.size
                 (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (BoxInt 64)))
               ;; def=FStar.UInt64.fsti(98,27-98,42); use=FStar.UInt64.fst(44,24-44,54)
               (or
                label_2
                ;; def=FStar.UInt64.fsti(98,27-98,42); use=FStar.UInt64.fst(44,24-44,54)
                (=
                 (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (FStar.UInt64.v @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(44,24-44,54)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(44,24-44,54)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(44,24-44,54)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(44,24-44,54)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(44,28-44,41)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
             ;; def=FStar.UInt.fsti(96,4-96,32); use=FStar.UInt64.fst(44,28-44,41)
             (implies
              ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt64.fst(44,28-44,41)
              (Valid
               ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt64.fst(44,28-44,41)
               (FStar.UInt.size
                (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (BoxInt 64)))
              ;; def=FStar.UInt.fsti(96,23-96,32); use=FStar.UInt64.fst(44,28-44,41)
              (= (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=FStar.UInt64.fst(25,8-44,54); use=FStar.UInt64.fst(44,24-44,54)
             (= (FStar.UInt.add_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(44,24-44,54)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 FStar.UInt64.t)
                ;; def=FStar.UInt64.fst(44,24-44,54); use=FStar.UInt64.fst(44,24-44,54)
                (=
                 @x4
                 (FStar.UInt64.Mk
                  (FStar.UInt.add_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 FStar.UInt64.t)
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x5 @x4))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x2 @x5)))
                 :qid @query.5)))
              :qid @query.4)))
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

; QUERY ID: (FStar.UInt64.add_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t) (c: FStar.UInt64.t).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.add_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(104,0-106,59); use=FStar.UInt64.fsti(104,0-106,59)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t) (HasType @x2 FStar.UInt64.t))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(106,32-106,39)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(104,15-104,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(104,15-104,32)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.add_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.add_mod (Term Term Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
; Equation for FStar.UInt.add_mod
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.add_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.add_mod))
  :named equation_FStar.UInt.add_mod))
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
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.add_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.add_mod))
  :named typing_FStar.UInt.add_mod))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.add_mod (FStar.UInt64.v a) (FStar.UInt64.v b) = FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.add_mod (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(46,18-46,42)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(106,21-106,57); use=FStar.UInt64.fst(46,18-46,42)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(106,21-106,57); use=FStar.UInt64.fst(46,18-46,42)
               (=
                (FStar.UInt.add_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(46,18-46,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(46,18-46,42)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(46,18-46,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(46,18-46,42)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.add_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.add_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.sub (Term Term Term) Term)
; Equation for FStar.UInt.sub
;;; Fact-ids: Name FStar.UInt.sub; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(102,4-102,7); use=FStar.UInt.fsti(102,4-102,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.sub @x0 @x1 @x2) (Prims.op_Subtraction @x1 @x2))
    :pattern ((FStar.UInt.sub @x0 @x1 @x2))
    :qid equation_FStar.UInt.sub))
  :named equation_FStar.UInt.sub))
; free var typing
;;; Fact-ids: Name FStar.UInt.sub; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(102,4-102,7); use=FStar.UInt.fsti(102,4-102,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt.fsti(103,12-103,28)
      (Valid
       ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt.fsti(103,12-103,28)
       (FStar.UInt.size (Prims.op_Subtraction @x1 @x2) @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.sub @x0 @x1 @x2) (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0)))
    :pattern ((FStar.UInt.sub @x0 @x1 @x2))
    :qid typing_FStar.UInt.sub))
  :named typing_FStar.UInt.sub))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     FStar.UInt.size (FStar.UInt64.v a - FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v a - FStar.UInt64.v b = FStar.UInt64.v pure_result ==> p pure_result) ==>
;     FStar.UInt.size (FStar.UInt64.v a - FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         FStar.UInt.sub (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result == FStar.UInt64.Mk (FStar.UInt.sub (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=FStar.UInt64.fsti(116,12-116,32); use=FStar.UInt64.fst(48,14-48,34)
          (Valid
           ;; def=FStar.UInt64.fsti(116,12-116,32); use=FStar.UInt64.fst(48,14-48,34)
           (FStar.UInt.size
            (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
            (BoxInt 64)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(48,14-48,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(117,21-117,36); use=FStar.UInt64.fst(48,14-48,34)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(117,21-117,36); use=FStar.UInt64.fst(48,14-48,34)
               (=
                (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(48,14-48,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(48,14-48,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(48,14-48,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(48,14-48,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt64.fst(48,18-48,21)
         (and
          ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt64.fst(48,18-48,21)
          (or
           label_3
           ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt64.fst(48,18-48,21)
           (Valid
            ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt64.fst(48,18-48,21)
            (FStar.UInt.size
             (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
             (BoxInt 64))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(48,18-48,21)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
              ;; def=FStar.UInt64.fst(25,8-48,34); use=FStar.UInt64.fst(48,14-48,34)
              (= (FStar.UInt.sub (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(48,14-48,34)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 FStar.UInt64.t)
                 ;; def=FStar.UInt64.fst(48,14-48,34); use=FStar.UInt64.fst(48,14-48,34)
                 (=
                  @x4
                  (FStar.UInt64.Mk
                   (FStar.UInt.sub (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
                ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt64.t)
                    ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                    (= @x5 @x4))
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (Valid
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (ApplyTT @x2 @x5)))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt64.sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.sub_underspec (Term Term Term) Term)
(declare-fun Tm_refine_109ae46bb20ad559af297346ec64ae4e (Term Term Term) Term)
; haseq for Tm_refine_109ae46bb20ad559af297346ec64ae4e
;;; Fact-ids: Name FStar.UInt.sub_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(107,62-107,72); use=FStar.UInt.fsti(107,62-107,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x0 @x1 @x2))))
    :qid haseqTm_refine_109ae46bb20ad559af297346ec64ae4e))
  :named haseqTm_refine_109ae46bb20ad559af297346ec64ae4e))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.sub_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(107,62-107,72); use=FStar.UInt.fsti(107,62-107,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(110,4-110,32); use=FStar.UInt.fsti(110,4-110,32)
      (implies
       ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt.fsti(110,4-110,18)
       (Valid
        ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt.fsti(110,4-110,18)
        (FStar.UInt.size (Prims.op_Subtraction @x2 @x3) @x4))
       ;; def=FStar.UInt.fsti(110,23-110,32); use=FStar.UInt.fsti(110,23-110,32)
       (= (Prims.op_Subtraction @x2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_109ae46bb20ad559af297346ec64ae4e))
  :named refinement_interpretation_Tm_refine_109ae46bb20ad559af297346ec64ae4e))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.sub_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(107,62-107,72); use=FStar.UInt.fsti(107,62-107,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_109ae46bb20ad559af297346ec64ae4e))
  :named refinement_kinding_Tm_refine_109ae46bb20ad559af297346ec64ae4e))
; free var typing
;;; Fact-ids: Name FStar.UInt.sub_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(107,4-107,17); use=FStar.UInt.fsti(107,4-107,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType
      (FStar.UInt.sub_underspec @x0 @x1 @x2)
      (Tm_refine_109ae46bb20ad559af297346ec64ae4e @x1 @x2 @x0)))
    :pattern ((FStar.UInt.sub_underspec @x0 @x1 @x2))
    :qid typing_FStar.UInt.sub_underspec))
  :named typing_FStar.UInt.sub_underspec))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         (FStar.UInt.size (FStar.UInt64.v a - FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a - FStar.UInt64.v b = FStar.UInt64.v pure_result) ==>
;         p pure_result) ==>
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         (FStar.UInt.size (FStar.UInt64.v a - FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a - FStar.UInt64.v b = pure_result) ==>
;         FStar.UInt.sub_underspec (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result ==
;             FStar.UInt64.Mk (FStar.UInt.sub_underspec (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_underspec’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(50,24-50,54)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              (implies
               ;; def=FStar.UInt64.fsti(126,4-126,22); use=FStar.UInt64.fst(50,24-50,54)
               (Valid
                ;; def=FStar.UInt64.fsti(126,4-126,22); use=FStar.UInt64.fst(50,24-50,54)
                (FStar.UInt.size
                 (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (BoxInt 64)))
               ;; def=FStar.UInt64.fsti(126,27-126,42); use=FStar.UInt64.fst(50,24-50,54)
               (or
                label_2
                ;; def=FStar.UInt64.fsti(126,27-126,42); use=FStar.UInt64.fst(50,24-50,54)
                (=
                 (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (FStar.UInt64.v @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(50,24-50,54)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(50,24-50,54)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(50,24-50,54)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(50,24-50,54)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(50,28-50,41)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
             ;; def=FStar.UInt.fsti(110,4-110,32); use=FStar.UInt64.fst(50,28-50,41)
             (implies
              ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt64.fst(50,28-50,41)
              (Valid
               ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt64.fst(50,28-50,41)
               (FStar.UInt.size
                (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (BoxInt 64)))
              ;; def=FStar.UInt.fsti(110,23-110,32); use=FStar.UInt64.fst(50,28-50,41)
              (= (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=FStar.UInt64.fst(25,8-50,54); use=FStar.UInt64.fst(50,24-50,54)
             (= (FStar.UInt.sub_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(50,24-50,54)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 FStar.UInt64.t)
                ;; def=FStar.UInt64.fst(50,24-50,54); use=FStar.UInt64.fst(50,24-50,54)
                (=
                 @x4
                 (FStar.UInt64.Mk
                  (FStar.UInt.sub_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 FStar.UInt64.t)
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x5 @x4))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x2 @x5)))
                 :qid @query.5)))
              :qid @query.4)))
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

; QUERY ID: (FStar.UInt64.sub_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t) (c: FStar.UInt64.t).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.sub_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(132,0-134,59); use=FStar.UInt64.fsti(132,0-134,59)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t) (HasType @x2 FStar.UInt64.t))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(134,32-134,39)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(132,15-132,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(132,15-132,32)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.sub_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.sub_mod (Term Term Term) Term)
; Equation for FStar.UInt.sub_mod
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.sub_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.sub_mod))
  :named equation_FStar.UInt.sub_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.sub_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.sub_mod))
  :named typing_FStar.UInt.sub_mod))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.sub_mod (FStar.UInt64.v a) (FStar.UInt64.v b) = FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.sub_mod (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(52,18-52,42)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(134,21-134,57); use=FStar.UInt64.fst(52,18-52,42)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(134,21-134,57); use=FStar.UInt64.fst(52,18-52,42)
               (=
                (FStar.UInt.sub_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(52,18-52,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(52,18-52,42)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(52,18-52,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(52,18-52,42)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.sub_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.sub_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.mul (Term Term Term) Term)
; Equation for FStar.UInt.mul
;;; Fact-ids: Name FStar.UInt.mul; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(116,4-116,7); use=FStar.UInt.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.mul @x0 @x1 @x2) (Prims.op_Star @x1 @x2))
    :pattern ((FStar.UInt.mul @x0 @x1 @x2))
    :qid equation_FStar.UInt.mul))
  :named equation_FStar.UInt.mul))
; free var typing
;;; Fact-ids: Name FStar.UInt.mul; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(116,4-116,7); use=FStar.UInt.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt.fsti(117,12-117,28)
      (Valid
       ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt.fsti(117,12-117,28)
       (FStar.UInt.size (Prims.op_Star @x1 @x2) @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.mul @x0 @x1 @x2) (Tm_refine_22e8629663f0cb1c9de86e57e73778e3 @x0)))
    :pattern ((FStar.UInt.mul @x0 @x1 @x2))
    :qid typing_FStar.UInt.mul))
  :named typing_FStar.UInt.mul))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     FStar.UInt.size (FStar.UInt64.v a * FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v a * FStar.UInt64.v b = FStar.UInt64.v pure_result ==> p pure_result) ==>
;     FStar.UInt.size (FStar.UInt64.v a * FStar.UInt64.v b) 64 /\
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         FStar.UInt.mul (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result == FStar.UInt64.Mk (FStar.UInt.mul (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=FStar.UInt64.fsti(144,12-144,32); use=FStar.UInt64.fst(54,14-54,34)
          (Valid
           ;; def=FStar.UInt64.fsti(144,12-144,32); use=FStar.UInt64.fst(54,14-54,34)
           (FStar.UInt.size (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(54,14-54,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(145,21-145,36); use=FStar.UInt64.fst(54,14-54,34)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(145,21-145,36); use=FStar.UInt64.fst(54,14-54,34)
               (= (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(54,14-54,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(54,14-54,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(54,14-54,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(54,14-54,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt64.fst(54,18-54,21)
         (and
          ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt64.fst(54,18-54,21)
          (or
           label_3
           ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt64.fst(54,18-54,21)
           (Valid
            ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt64.fst(54,18-54,21)
            (FStar.UInt.size (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(54,18-54,21)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
              ;; def=FStar.UInt64.fst(25,8-54,34); use=FStar.UInt64.fst(54,14-54,34)
              (= (FStar.UInt.mul (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(54,14-54,34)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 FStar.UInt64.t)
                 ;; def=FStar.UInt64.fst(54,14-54,34); use=FStar.UInt64.fst(54,14-54,34)
                 (=
                  @x4
                  (FStar.UInt64.Mk
                   (FStar.UInt.mul (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
                ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt64.t)
                    ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                    (= @x5 @x4))
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (Valid
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (ApplyTT @x2 @x5)))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt64.mul, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.mul_underspec (Term Term Term) Term)
(declare-fun Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 (Term Term Term) Term)
; haseq for Tm_refine_da53b24a1cdb1c8ed081ed8c81085177
;;; Fact-ids: Name FStar.UInt.mul_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(121,62-121,72); use=FStar.UInt.fsti(121,62-121,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x0 @x1 @x2))))
    :qid haseqTm_refine_da53b24a1cdb1c8ed081ed8c81085177))
  :named haseqTm_refine_da53b24a1cdb1c8ed081ed8c81085177))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.mul_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(121,62-121,72); use=FStar.UInt.fsti(121,62-121,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(124,4-124,32); use=FStar.UInt.fsti(124,4-124,32)
      (implies
       ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt.fsti(124,4-124,18)
       (Valid
        ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt.fsti(124,4-124,18)
        (FStar.UInt.size (Prims.op_Star @x2 @x3) @x4))
       ;; def=FStar.UInt.fsti(124,23-124,32); use=FStar.UInt.fsti(124,23-124,32)
       (= (Prims.op_Star @x2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_da53b24a1cdb1c8ed081ed8c81085177))
  :named refinement_interpretation_Tm_refine_da53b24a1cdb1c8ed081ed8c81085177))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.mul_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(121,62-121,72); use=FStar.UInt.fsti(121,62-121,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_da53b24a1cdb1c8ed081ed8c81085177))
  :named refinement_kinding_Tm_refine_da53b24a1cdb1c8ed081ed8c81085177))
; free var typing
;;; Fact-ids: Name FStar.UInt.mul_underspec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(121,4-121,17); use=FStar.UInt.fsti(121,4-121,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType
      (FStar.UInt.mul_underspec @x0 @x1 @x2)
      (Tm_refine_da53b24a1cdb1c8ed081ed8c81085177 @x1 @x2 @x0)))
    :pattern ((FStar.UInt.mul_underspec @x0 @x1 @x2))
    :qid typing_FStar.UInt.mul_underspec))
  :named typing_FStar.UInt.mul_underspec))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         (FStar.UInt.size (FStar.UInt64.v a * FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a * FStar.UInt64.v b = FStar.UInt64.v pure_result) ==>
;         p pure_result) ==>
;     (forall (pure_result: FStar.UInt.uint_t 64).
;         (FStar.UInt.size (FStar.UInt64.v a * FStar.UInt64.v b) 64 ==>
;           FStar.UInt64.v a * FStar.UInt64.v b = pure_result) ==>
;         FStar.UInt.mul_underspec (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;         (forall (any_result: FStar.UInt64.t).
;             any_result ==
;             FStar.UInt64.Mk (FStar.UInt.mul_underspec (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;             (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_underspec’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(56,24-56,54)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              (implies
               ;; def=FStar.UInt64.fsti(154,4-154,22); use=FStar.UInt64.fst(56,24-56,54)
               (Valid
                ;; def=FStar.UInt64.fsti(154,4-154,22); use=FStar.UInt64.fst(56,24-56,54)
                (FStar.UInt.size
                 (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (BoxInt 64)))
               ;; def=FStar.UInt64.fsti(154,27-154,42); use=FStar.UInt64.fst(56,24-56,54)
               (or
                label_2
                ;; def=FStar.UInt64.fsti(154,27-154,42); use=FStar.UInt64.fst(56,24-56,54)
                (= (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (FStar.UInt64.v @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(56,24-56,54)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(56,24-56,54)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(56,24-56,54)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(56,24-56,54)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(56,28-56,41)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.UInt.uint_t (BoxInt 64)))
             ;; def=FStar.UInt.fsti(124,4-124,32); use=FStar.UInt64.fst(56,28-56,41)
             (implies
              ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt64.fst(56,28-56,41)
              (Valid
               ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt64.fst(56,28-56,41)
               (FStar.UInt.size
                (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (BoxInt 64)))
              ;; def=FStar.UInt.fsti(124,23-124,32); use=FStar.UInt64.fst(56,28-56,41)
              (= (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
             ;; def=FStar.UInt64.fst(25,8-56,54); use=FStar.UInt64.fst(56,24-56,54)
             (= (FStar.UInt.mul_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x3))
            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(56,24-56,54)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 FStar.UInt64.t)
                ;; def=FStar.UInt64.fst(56,24-56,54); use=FStar.UInt64.fst(56,24-56,54)
                (=
                 @x4
                 (FStar.UInt64.Mk
                  (FStar.UInt.mul_underspec (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 FStar.UInt64.t)
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x5 @x4))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x2 @x5)))
                 :qid @query.5)))
              :qid @query.4)))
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

; QUERY ID: (FStar.UInt64.mul_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t) (c: FStar.UInt64.t).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.mul_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(160,0-162,59); use=FStar.UInt64.fsti(160,0-162,59)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t) (HasType @x2 FStar.UInt64.t))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(162,32-162,39)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(160,15-160,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(160,15-160,32)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.mul_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.mul_mod (Term Term Term) Term)
; Equation for FStar.UInt.mul_mod
;;; Fact-ids: Name FStar.UInt.mul_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(126,4-126,11); use=FStar.UInt.fsti(126,4-126,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mul_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.mul_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mul_mod))
  :named equation_FStar.UInt.mul_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt.mul_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(126,4-126,11); use=FStar.UInt.fsti(126,4-126,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.mul_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mul_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mul_mod))
  :named typing_FStar.UInt.mul_mod))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.mul_mod (FStar.UInt64.v a) (FStar.UInt64.v b) = FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.mul_mod (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(58,18-58,42)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(162,21-162,57); use=FStar.UInt64.fst(58,18-58,42)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(162,21-162,57); use=FStar.UInt64.fst(58,18-58,42)
               (=
                (FStar.UInt.mul_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(58,18-58,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(58,18-58,42)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(58,18-58,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(58,18-58,42)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.mul_mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.mul_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_79d30f0bd2097427fe8d96697e20df0f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_79d30f0bd2097427fe8d96697e20df0f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(167,14-167,29); use=FStar.UInt64.fsti(167,14-167,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f)
     (and
      (HasTypeFuel @u0 @x1 FStar.UInt64.t)
      ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.UInt64.fsti(167,19-167,27)
      (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
    :qid refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
  :named refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
; haseq for Tm_refine_79d30f0bd2097427fe8d96697e20df0f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
   (Valid (Prims.hasEq U_zero FStar.UInt64.t)))
  :named haseqTm_refine_79d30f0bd2097427fe8d96697e20df0f))
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t{FStar.UInt64.v b <> 0}) (c: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt64.v b) 64 ==> FStar.UInt64.v b <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.div’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(167,0-169,38); use=FStar.UInt64.fsti(167,0-169,38)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.UInt64.t)
       (HasType @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f)
       (HasType @x2 FStar.UInt64.t)
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fsti(167,11-167,38)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt64.fsti(167,11-167,38)
        (FStar.UInt.size (FStar.UInt64.v @x1) (BoxInt 64))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt64.fsti(169,27-169,30)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt64.fsti(167,11-167,38)
       (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt64.div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.div (Term Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
(declare-fun Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 (Term Term Term) Term)
; Equation for FStar.UInt.div
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,4-142,7); use=FStar.UInt.fsti(142,4-142,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.div @x0 @x1 @x2) (Prims.op_Division @x1 @x2))
    :pattern ((FStar.UInt.div @x0 @x1 @x2))
    :qid equation_FStar.UInt.div))
  :named equation_FStar.UInt.div))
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
; haseq for Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2))))
    :qid haseqTm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named haseqTm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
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
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(144,21-144,41); use=FStar.UInt.fsti(144,21-144,41)
      (implies
       ;; def=FStar.UInt.fsti(144,21-144,27); use=FStar.UInt.fsti(144,21-144,27)
       (not (= @x2 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(144,32-144,41); use=FStar.UInt.fsti(144,32-144,41)
       (= (Prims.op_Division @x3 @x2) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named refinement_interpretation_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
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
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named refinement_kinding_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
; free var typing
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,4-142,7); use=FStar.UInt.fsti(142,4-142,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(143,12-143,28)
      (Valid
       ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(143,12-143,28)
       (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.div @x0 @x1 @x2) (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x1 @x0)))
    :pattern ((FStar.UInt.div @x0 @x1 @x2))
    :qid typing_FStar.UInt.div))
  :named typing_FStar.UInt.div))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_79d30f0bd2097427fe8d96697e20df0f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_79d30f0bd2097427fe8d96697e20df0f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(167,14-167,29); use=FStar.UInt64.fst(60,4-60,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f)
     (and
      (HasTypeFuel @u0 @x1 FStar.UInt64.t)
      ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.UInt64.fst(60,4-60,7)
      (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
    :qid refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
  :named refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
; haseq for Tm_refine_79d30f0bd2097427fe8d96697e20df0f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
   (Valid (Prims.hasEq U_zero FStar.UInt64.t)))
  :named haseqTm_refine_79d30f0bd2097427fe8d96697e20df0f))
(declare-fun Tm_refine_433b266239274204f1ad9f828bc97bc2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_433b266239274204f1ad9f828bc97bc2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_433b266239274204f1ad9f828bc97bc2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt64.fst(60,18-60,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_433b266239274204f1ad9f828bc97bc2)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt64.fst(60,18-60,21)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_433b266239274204f1ad9f828bc97bc2))
    :qid refinement_interpretation_Tm_refine_433b266239274204f1ad9f828bc97bc2))
  :named refinement_interpretation_Tm_refine_433b266239274204f1ad9f828bc97bc2))
; haseq for Tm_refine_433b266239274204f1ad9f828bc97bc2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_433b266239274204f1ad9f828bc97bc2))
   (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64)))))
  :named haseqTm_refine_433b266239274204f1ad9f828bc97bc2))
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t{FStar.UInt64.v b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt64.v a / FStar.UInt64.v b = FStar.UInt64.v pure_result ==> p pure_result) ==>
;     FStar.UInt64.v b <> 0 /\
;     (forall (return_val: b: FStar.UInt.uint_t 64 {b <> 0}).
;         return_val == FStar.UInt64.v b ==>
;         FStar.UInt.size (FStar.UInt64.v a / FStar.UInt64.v b) 64 /\
;         (forall (pure_result: FStar.UInt.uint_t 64).
;             (FStar.UInt64.v b <> 0 ==> FStar.UInt64.v a / FStar.UInt64.v b = pure_result) ==>
;             FStar.UInt.div (FStar.UInt64.v a) (FStar.UInt64.v b) == pure_result ==>
;             (forall (any_result: FStar.UInt64.t).
;                 any_result == FStar.UInt64.Mk (FStar.UInt.div (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;                 (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(60,14-60,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(169,21-169,36); use=FStar.UInt64.fst(60,14-60,34)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(169,21-169,36); use=FStar.UInt64.fst(60,14-60,34)
               (= (Prims.op_Division (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(60,14-60,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(60,14-60,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(60,14-60,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(60,14-60,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt64.fst(60,14-60,34)
         (and
          ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt64.fst(60,28-60,33)
          (or
           label_3
           ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt64.fst(60,28-60,33)
           (not (= (FStar.UInt64.v @x1) (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt64.fst(60,14-60,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_433b266239274204f1ad9f828bc97bc2)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt64.fst(60,14-60,34)
              (= @x3 (FStar.UInt64.v @x1)))
             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt64.fst(60,18-60,21)
             (and
              ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt64.fst(60,18-60,21)
              (or
               label_4
               ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt64.fst(60,18-60,21)
               (Valid
                ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt64.fst(60,18-60,21)
                (FStar.UInt.size
                 (Prims.op_Division (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (BoxInt 64))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(60,18-60,21)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.UInt.uint_t (BoxInt 64)))
                  ;; def=FStar.UInt.fsti(144,21-144,41); use=FStar.UInt64.fst(60,18-60,21)
                  (implies
                   ;; def=FStar.UInt.fsti(144,21-144,27); use=FStar.UInt64.fst(60,18-60,21)
                   (not (= (FStar.UInt64.v @x1) (BoxInt 0)))
                   ;; def=FStar.UInt.fsti(144,32-144,41); use=FStar.UInt64.fst(60,18-60,21)
                   (= (Prims.op_Division (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x4))
                  ;; def=FStar.UInt64.fst(25,8-60,34); use=FStar.UInt64.fst(60,14-60,34)
                  (= (FStar.UInt.div (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(60,14-60,34)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 FStar.UInt64.t)
                     ;; def=FStar.UInt64.fst(60,14-60,34); use=FStar.UInt64.fst(60,14-60,34)
                     (=
                      @x5
                      (FStar.UInt64.Mk
                       (FStar.UInt.div (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
                    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 FStar.UInt64.t)
                        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                        (= @x6 @x5))
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (Valid
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (ApplyTT @x2 @x6)))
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

; QUERY ID: (FStar.UInt64.div, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_79d30f0bd2097427fe8d96697e20df0f () Term)
; haseq for Tm_refine_79d30f0bd2097427fe8d96697e20df0f
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
   (Valid (Prims.hasEq U_zero FStar.UInt64.t)))
  :named haseqTm_refine_79d30f0bd2097427fe8d96697e20df0f))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,14-167,29); use=FStar.UInt64.fst(60,4-60,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f)
     (and
      (HasTypeFuel @u0 @x1 FStar.UInt64.t)
      ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.UInt64.fst(60,4-60,7)
      (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
    :qid refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
  :named refinement_interpretation_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (HasType Tm_refine_79d30f0bd2097427fe8d96697e20df0f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t{FStar.UInt64.v b <> 0}) (c: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.UInt.uint_t 64) /\
;   (forall (return_val: Prims.eqtype). return_val == FStar.UInt.uint_t 64 ==> FStar.UInt64.v b <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.rem’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(176,0-178,55); use=FStar.UInt64.fsti(176,0-178,55)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.UInt64.t)
       (HasType @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f)
       (HasType @x2 FStar.UInt64.t))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt64.fsti(176,11-176,38)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(178,32-178,35)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(176,11-176,38)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(176,11-176,38)
         (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt64.fsti(176,11-176,38)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt64.fsti(176,11-176,38)
           (= @x3 (FStar.UInt.uint_t (BoxInt 64))))
          ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt64.fsti(178,42-178,47)
          (or
           label_2
           ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt64.fsti(176,11-176,38)
           (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt64.rem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.mod (Term Term Term) Term)
; Equation for FStar.UInt.mod
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mod @x0 @x1 @x2)
     (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mod))
  :named equation_FStar.UInt.mod))
; free var typing
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mod))
  :named typing_FStar.UInt.mod))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_433b266239274204f1ad9f828bc97bc2 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_433b266239274204f1ad9f828bc97bc2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_433b266239274204f1ad9f828bc97bc2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(161,30-161,50); use=FStar.UInt64.fst(62,18-62,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_433b266239274204f1ad9f828bc97bc2)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt64.fst(62,18-62,21)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_433b266239274204f1ad9f828bc97bc2))
    :qid refinement_interpretation_Tm_refine_433b266239274204f1ad9f828bc97bc2))
  :named refinement_interpretation_Tm_refine_433b266239274204f1ad9f828bc97bc2))
; haseq for Tm_refine_433b266239274204f1ad9f828bc97bc2
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_433b266239274204f1ad9f828bc97bc2))
   (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64)))))
  :named haseqTm_refine_433b266239274204f1ad9f828bc97bc2))
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t{FStar.UInt64.v b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.mod (FStar.UInt64.v a) (FStar.UInt64.v b) = FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     FStar.UInt64.v b <> 0 /\
;     (forall (return_val: b: FStar.UInt.uint_t 64 {b <> 0}).
;         return_val == FStar.UInt64.v b ==>
;         (forall (any_result: FStar.UInt.uint_t 64).
;             FStar.UInt.mod (FStar.UInt64.v a) (FStar.UInt64.v b) == any_result ==>
;             (forall (any_result: FStar.UInt64.t).
;                 any_result == FStar.UInt64.Mk (FStar.UInt.mod (FStar.UInt64.v a) (FStar.UInt64.v b)) ==>
;                 (forall (return_val: FStar.UInt64.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rem’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 Tm_refine_79d30f0bd2097427fe8d96697e20df0f))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(62,14-62,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(178,21-178,53); use=FStar.UInt64.fst(62,14-62,34)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(178,21-178,53); use=FStar.UInt64.fst(62,14-62,34)
               (=
                (FStar.UInt.mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(62,14-62,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(62,14-62,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(62,14-62,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(62,14-62,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt64.fst(62,14-62,34)
         (and
          ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt64.fst(62,28-62,33)
          (or
           label_3
           ;; def=FStar.UInt.fsti(161,42-161,48); use=FStar.UInt64.fst(62,28-62,33)
           (not (= (FStar.UInt64.v @x1) (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt64.fst(62,14-62,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_433b266239274204f1ad9f828bc97bc2)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt64.fst(62,14-62,34)
              (= @x3 (FStar.UInt64.v @x1)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(62,14-62,34)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t (BoxInt 64)))
                 ;; def=FStar.UInt64.fst(25,8-62,34); use=FStar.UInt64.fst(62,14-62,34)
                 (= (FStar.UInt.mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt64.fst(62,14-62,34)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt64.t)
                    ;; def=FStar.UInt64.fst(62,14-62,34); use=FStar.UInt64.fst(62,14-62,34)
                    (=
                     @x5
                     (FStar.UInt64.Mk
                      (FStar.UInt.mod (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 FStar.UInt64.t)
                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                       (= @x6 @x5))
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (ApplyTT @x2 @x6)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt64.rem, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t) (z: FStar.UInt64.t).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.UInt.uint_t 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt64.logand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt64.fsti(185,0-187,45); use=FStar.UInt64.fsti(185,0-187,45)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t) (HasType @x2 FStar.UInt64.t))
      ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(187,26-187,32)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(185,14-185,31)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.UInt64.fsti(185,14-185,31)
        (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64))))))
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

; QUERY ID: (FStar.UInt64.logand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logand_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.logand (Term Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logand_vec @x0 @x1 @x2)
     (FStar.BitVector.logand_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.from_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.from_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.to_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
; Equation for FStar.UInt.logand
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logand @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logand_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid equation_FStar.UInt.logand))
  :named equation_FStar.UInt.logand))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logand_vec
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_AmpAmp
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_AmpAmp
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logand_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.UInt.from_vec
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (BoxInt 0)
        (Prims.op_Addition
         (Prims.op_Star
          (BoxInt 2)
          (FStar.UInt.from_vec.fuel_instrumented
           @u0
           (Prims.op_Subtraction @x1 (BoxInt 1))
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            @x2
            (BoxInt 0)
            (Prims.op_Subtraction @x1 (BoxInt 1)))))
         (let
           ((@lb4 (FStar.Seq.Base.index U_zero Prims.bool @x2 (Prims.op_Subtraction @x1 (BoxInt 1)))))
          (ite (= @lb4 (BoxBool true)) (BoxInt 1) (BoxInt 0))))))))
    :weight 0
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.UInt.to_vec
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (=
      (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.empty U_zero Prims.bool)
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (Prims.op_Division @x2 (BoxInt 2)))
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Equality Prims.int (Prims.op_Modulus @x2 (BoxInt 2)) (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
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
; haseq for Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))))
    :qid haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
; Lemma: FStar.BitVector.logand_vec_definition
;;; Fact-ids: Name FStar.BitVector.logand_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(52,21-52,75); use=FStar.BitVector.fsti(52,21-52,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_AmpAmp
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logand_vec_definition))
  :named lemma_FStar.BitVector.logand_vec_definition))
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
; Lemma: FStar.UInt.index_to_vec_ones
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(432,17-434,68); use=FStar.UInt.fsti(432,17-434,68)
     (and
      ;; def=FStar.UInt.fsti(432,18-432,34); use=FStar.UInt.fsti(432,18-432,34)
      (<=
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x0)))
      ;; def=FStar.UInt.fsti(433,10-433,67); use=FStar.UInt.fsti(433,10-433,67)
      (implies
       ;; def=FStar.UInt.fsti(433,11-433,20); use=FStar.UInt.fsti(433,11-433,20)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)))
       ;; def=FStar.UInt.fsti(433,25-433,66); use=FStar.UInt.fsti(433,25-433,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool false)))
      ;; def=FStar.UInt.fsti(434,10-434,67); use=FStar.UInt.fsti(434,10-434,67)
      (implies
       ;; def=FStar.UInt.fsti(434,11-434,21); use=FStar.UInt.fsti(434,11-434,21)
       (<= (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)) (BoxInt_proj_0 @x2))
       ;; def=FStar.UInt.fsti(434,26-434,66); use=FStar.UInt.fsti(434,26-434,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool true)))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
       @x2))
    :qid lemma_FStar.UInt.index_to_vec_ones))
  :named lemma_FStar.UInt.index_to_vec_ones))
; Lemma: FStar.UInt.inverse_aux
;;; Fact-ids: Name FStar.UInt.inverse_aux; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(196,33-196,78); use=FStar.UInt.fsti(196,33-196,78)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2))
    :qid lemma_FStar.UInt.inverse_aux))
  :named lemma_FStar.UInt.inverse_aux))
; Lemma: FStar.UInt.inverse_num_lemma
;;; Fact-ids: Name FStar.UInt.inverse_num_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fsti(204,33-204,60)
     (=
      @x1
      (FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1))))
    :pattern
     ((FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_num_lemma))
  :named lemma_FStar.UInt.inverse_num_lemma))
; Lemma: FStar.UInt.inverse_vec_lemma
;;; Fact-ids: Name FStar.UInt.inverse_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
     (Valid
      ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
      (FStar.Seq.Base.equal
       U_zero
       Prims.bool
       @x1
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))))
    :pattern
     ((FStar.UInt.to_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_vec_lemma))
  :named lemma_FStar.UInt.inverse_vec_lemma))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(430,47-430,53); use=FStar.UInt.fsti(430,47-430,53)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2)))
    :qid refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2) (FStar.UInt.uint_t @x1)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (HasType (FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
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
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logand_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logand_vec))
  :named typing_FStar.BitVector.logand_vec))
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
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid typing_FStar.UInt.from_vec))
  :named typing_FStar.UInt.from_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logand @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid typing_FStar.UInt.logand))
  :named typing_FStar.UInt.logand))
; free var typing
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid typing_FStar.UInt.to_vec))
  :named typing_FStar.UInt.to_vec))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.logand (FStar.UInt64.v x) (FStar.UInt64.v y) = FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.logand (FStar.UInt64.v x) (FStar.UInt64.v y)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(64,17-64,40)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt64.fst(64,17-64,40)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt64.fst(64,17-64,40)
               (=
                (FStar.UInt.logand (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(64,17-64,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(64,17-64,40)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(64,17-64,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(64,17-64,40)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.logand (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.logand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.UInt.logxor (Term Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logxor_vec @x0 @x1 @x2)
     (FStar.BitVector.logxor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
; Equation for FStar.UInt.logxor
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logxor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logxor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logxor))
  :named equation_FStar.UInt.logxor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logxor_vec
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_disEquality
          Prims.bool
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_disEquality
           Prims.bool
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logxor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logxor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logxor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(63,21-63,75); use=FStar.BitVector.fsti(63,21-63,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_disEquality
       Prims.bool
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logxor_vec_definition))
  :named lemma_FStar.BitVector.logxor_vec_definition))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logxor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logxor_vec))
  :named typing_FStar.BitVector.logxor_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logxor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logxor))
  :named typing_FStar.UInt.logxor))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.logxor (FStar.UInt64.v x) (FStar.UInt64.v y) == FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.logxor (FStar.UInt64.v x) (FStar.UInt64.v y)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(66,17-66,40)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(192,21-192,44); use=FStar.UInt64.fst(66,17-66,40)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(192,21-192,44); use=FStar.UInt64.fst(66,17-66,40)
               (=
                (FStar.UInt.logxor (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(66,17-66,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(66,17-66,40)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(66,17-66,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(66,17-66,40)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.logxor (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.logxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.UInt.logor (Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logor_vec @x0 @x1 @x2)
     (FStar.BitVector.logor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
; Equation for FStar.UInt.logor
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logor))
  :named equation_FStar.UInt.logor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logor_vec
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_BarBar
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_BarBar
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(74,21-74,74); use=FStar.BitVector.fsti(74,21-74,74)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_BarBar
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logor_vec_definition))
  :named lemma_FStar.BitVector.logor_vec_definition))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logor_vec))
  :named typing_FStar.BitVector.logor_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logor))
  :named typing_FStar.UInt.logor))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.logor (FStar.UInt64.v x) (FStar.UInt64.v y) == FStar.UInt64.v pure_result ==>
;         p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.logor (FStar.UInt64.v x) (FStar.UInt64.v y)) ==>
;         p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logor’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.UInt64.t) (HasType @x1 FStar.UInt64.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(68,16-68,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(197,21-197,43); use=FStar.UInt64.fst(68,16-68,38)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(197,21-197,43); use=FStar.UInt64.fst(68,16-68,38)
               (=
                (FStar.UInt.logor (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (FStar.UInt64.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(68,16-68,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(68,16-68,38)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(68,16-68,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(68,16-68,38)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.Mk
               (FStar.UInt.logor (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.UInt64.logor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.lognot_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.lognot_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.lognot (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BitVector.lognot_vec @x0 @x1)
     (FStar.BitVector.lognot_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
; Equation for FStar.UInt.lognot
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.lognot @x0 @x1)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.lognot_vec @x0 (FStar.UInt.to_vec @x0 @x1))))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid equation_FStar.UInt.lognot))
  :named equation_FStar.UInt.lognot))
; Equation for fuel-instrumented recursive function: FStar.BitVector.lognot_vec
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
         (FStar.BitVector.lognot_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
; Lemma: FStar.BitVector.lognot_vec_definition
;;; Fact-ids: Name FStar.BitVector.lognot_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(85,21-85,64); use=FStar.BitVector.fsti(85,21-85,64)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2)
      (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2))
    :qid lemma_FStar.BitVector.lognot_vec_definition))
  :named lemma_FStar.BitVector.lognot_vec_definition))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.lognot_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid typing_FStar.BitVector.lognot_vec))
  :named typing_FStar.BitVector.lognot_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lognot @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid typing_FStar.UInt.lognot))
  :named typing_FStar.UInt.lognot))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt64.t).
;     (forall (pure_result: FStar.UInt64.t).
;         FStar.UInt.lognot (FStar.UInt64.v x) == FStar.UInt64.v pure_result ==> p pure_result) ==>
;     (forall (return_val: FStar.UInt64.t).
;         return_val == FStar.UInt64.Mk (FStar.UInt.lognot (FStar.UInt64.v x)) ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lognot’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 FStar.UInt64.t)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.UInt64.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt64.fst(70,15-70,32)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.UInt64.t))
              ;; def=FStar.UInt64.fsti(202,21-202,40); use=FStar.UInt64.fst(70,15-70,32)
              (or
               label_2
               ;; def=FStar.UInt64.fsti(202,21-202,40); use=FStar.UInt64.fst(70,15-70,32)
               (= (FStar.UInt.lognot (BoxInt 64) (FStar.UInt64.v @x0)) (FStar.UInt64.v @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(70,15-70,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(70,15-70,32)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(70,15-70,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt64.fst(70,15-70,32)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 FStar.UInt64.t)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x2 (FStar.UInt64.Mk (FStar.UInt.lognot (BoxInt 64) (FStar.UInt64.v @x0)))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.UInt64.lognot, 1)
; STATUS: unsat
