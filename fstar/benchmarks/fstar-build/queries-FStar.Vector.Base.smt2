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

(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.Vector.Base.len_t (Dummy_sort) Term)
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
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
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
; Equation for FStar.Vector.Base.len_t
;;; Fact-ids: Name FStar.Vector.Base.len_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
     (FStar.Vector.Base.len_t @u0)
     (FStar.UInt32.t Dummy_value))
    :pattern
     (;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
      (FStar.Vector.Base.len_t @u0))
    :qid equation_FStar.Vector.Base.len_t))
  :named equation_FStar.Vector.Base.len_t))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.len_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Vector.Base.len_t @u0) Prims.eqtype)
    :pattern ((FStar.Vector.Base.len_t @u0))
    :qid typing_FStar.Vector.Base.len_t))
  :named typing_FStar.Vector.Base.len_t))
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,14-21,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,14-21,45)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(21,14-21,45)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,14-21,45)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,14-21,45)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
    :qid refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
  :named refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; haseq for Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t).
;   (* - Could not prove post-condition *)
;   forall (s: FStar.Seq.Base.seq a).
;     (FStar.Seq.Base.length s >= 0 ==>
;       FStar.Seq.Base.length s >= 0 \/ FStar.UInt.size (FStar.Seq.Base.length s) 32) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;         return_val == FStar.Seq.Base.length s ==>
;         FStar.UInt.size (FStar.UInt32.v l) 32 ==>
;         FStar.UInt32.v l >= 0 \/ FStar.UInt.size (FStar.UInt32.v l) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raw’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.Vector.Base.len_t Dummy_value)))
      ;; def=FStar.Vector.Base.fst(21,14-21,45); use=FStar.Vector.Base.fst(21,14-21,45)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Seq.Base.seq a @x0))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fst(21,14-21,45)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(21,24-21,34)
           (>= (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,24-21,34)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(21,24-21,34)
            (>= (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,24-21,34)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,24-21,34)
             (FStar.UInt.size (FStar.Seq.Base.length a @x0 @x2) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fst(21,14-21,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fst(21,14-21,45)
              (= @x3 (FStar.Seq.Base.length a @x0 @x2))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
               (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(21,37-21,44)
              (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
               (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.raw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.raw (Universe Term Term) Term)
(declare-fun Tm_refine_a335a849ae497b251b784d3b1741cd0e (Universe Term Term) Term)
; Equation for FStar.Vector.Base.raw
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(21,4-21,7); use=FStar.Vector.Base.fst(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Vector.Base.raw @u0 @x1 @x2)
     (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u0 @x1 @x2))
    :pattern ((FStar.Vector.Base.raw @u0 @x1 @x2))
    :qid equation_FStar.Vector.Base.raw))
  :named equation_FStar.Vector.Base.raw))
; haseq for Tm_refine_a335a849ae497b251b784d3b1741cd0e
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,45); use=FStar.Vector.Base.fst(21,14-21,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u0 @x1 @x2))))
    :qid haseqTm_refine_a335a849ae497b251b784d3b1741cd0e))
  :named haseqTm_refine_a335a849ae497b251b784d3b1741cd0e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,45); use=FStar.Vector.Base.fst(21,14-21,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(21,24-21,44)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (FStar.UInt32.v @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a335a849ae497b251b784d3b1741cd0e))
  :named refinement_interpretation_Tm_refine_a335a849ae497b251b784d3b1741cd0e))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,45); use=FStar.Vector.Base.fst(21,14-21,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a335a849ae497b251b784d3b1741cd0e @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a335a849ae497b251b784d3b1741cd0e))
  :named refinement_kinding_Tm_refine_a335a849ae497b251b784d3b1741cd0e))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(21,4-21,7); use=FStar.Vector.Base.fst(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Vector.Base.len_t Dummy_value)))
     (HasType (FStar.Vector.Base.raw @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.Vector.Base.raw @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.raw))
  :named typing_FStar.Vector.Base.raw))
(push) ;; push{1
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v l) 32 ==> FStar.UInt32.v l >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raw_length’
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
       (HasType @x0 (Tm_type uu___25))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___25 @x0 @x1))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(82,61-82,68)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(82,61-82,68)
        (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(82,61-82,68)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(82,61-82,68)
       (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Vector.Base.raw_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (s: FStar.Seq.Base.seq a).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal’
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
   ;; def=FStar.Vector.Base.fsti(89,0-93,48); use=FStar.Vector.Base.fsti(89,0-93,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___41))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___41 @x0 @x1)))
      ;; def=FStar.Vector.Base.fsti(90,7-93,48); use=FStar.Vector.Base.fsti(90,7-93,48)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Seq.Base.seq uu___41 @x0))
         ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(93,23-93,29)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(93,23-93,29)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(93,23-93,29)
           (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.Vector.Base.reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.raw_length (Universe Term Term Term) Term)
; Equation for FStar.Vector.Base.raw_length
;;; Fact-ids: Name FStar.Vector.Base.raw_length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(82,4-82,14); use=FStar.Vector.Base.fsti(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3) (FStar.UInt32.v @x2))
    :pattern ((FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.raw_length))
  :named equation_FStar.Vector.Base.raw_length))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.raw_length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(82,4-82,14); use=FStar.Vector.Base.fsti(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.raw_length))
  :named typing_FStar.Vector.Base.raw_length))
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *)
;   FStar.Seq.Base.length v = FStar.UInt32.v l ==>
;   FStar.Seq.Base.length v = FStar.Vector.Base.raw_length v
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal’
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
       (HasType @x0 (Tm_type uu___41))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___41 @x0 @x1))
       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(25,21-25,22)
       (= (FStar.Seq.Base.length uu___41 @x0 @x2) (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fst(25,21-25,22)
      (or
       label_1
       ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fst(25,21-25,22)
       (= (FStar.Seq.Base.length uu___41 @x0 @x2) (FStar.Vector.Base.raw_length uu___41 @x0 @x1 @x2))))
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

; QUERY ID: (FStar.Vector.Base.reveal, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___59 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fsti(97,15-97,35)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; haseq for Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1))))
    :qid haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s < Prims.pow2 32}).
;   (* - Subtyping check failed\n  - Expected type FStar.UInt.uint_t FStar.UInt32.n got type Prims.nat *)
;   FStar.Seq.Base.length s >= 0 ==> FStar.UInt.size (FStar.Seq.Base.length s) 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.hide’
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
   ;; def=FStar.Vector.Base.fsti(95,0-98,46); use=FStar.Vector.Base.fsti(95,0-98,46)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___59))
       (HasType @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed uu___59 @x0))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(98,32-98,44)
       (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___59 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(98,32-98,44)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(98,32-98,44)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(98,32-98,44)
        (FStar.UInt.size (FStar.Seq.Base.length uu___59 @x0 @x1) (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.hide, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___59 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fst(26,4-26,8)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; haseq for Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1))))
    :qid haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))

; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s < Prims.pow2 32}).
;   (* - Could not prove post-condition *)
;   FStar.Seq.Base.length s < Prims.pow2 32 ==>
;   FStar.Seq.Base.length s = FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length s))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let hide’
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
      (and
       (HasType @x0 (Tm_type uu___59))
       (HasType @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed uu___59 @x0))
       ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fst(26,16-26,17)
       (<
        (BoxInt_proj_0 (FStar.Seq.Base.length uu___59 @x0 @x1))
        (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))
      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(26,16-26,17)
      (or
       label_1
       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(26,16-26,17)
       (=
        (FStar.Seq.Base.length uu___59 @x0 @x1)
        (FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___59 @x0 @x1))))))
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

; QUERY ID: (FStar.Vector.Base.hide, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.hide (Universe Term Term) Term)
(declare-fun FStar.Vector.Base.reveal (Universe Term Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed (Universe Term) Term)
(declare-fun Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e () Term)
(declare-fun Tm_refine_a628b92a37db5834da3188049f9912fa (Universe Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Vector.Base.hide
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(26,4-26,8); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Vector.Base.hide @u0 @x1 @x2) @x2)
    :pattern ((FStar.Vector.Base.hide @u0 @x1 @x2))
    :qid equation_FStar.Vector.Base.hide))
  :named equation_FStar.Vector.Base.hide))
; Equation for FStar.Vector.Base.reveal
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(25,4-25,10); use=FStar.Vector.Base.fst(25,4-25,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3) @x3)
    :pattern ((FStar.Vector.Base.reveal @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.reveal))
  :named equation_FStar.Vector.Base.reveal))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1))))
    :qid haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; haseq for Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; haseq for Tm_refine_a628b92a37db5834da3188049f9912fa
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fst(25,4-25,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a628b92a37db5834da3188049f9912fa))
  :named haseqTm_refine_a628b92a37db5834da3188049f9912fa))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fst(26,4-26,8)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
    :qid refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
  :named refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fst(25,4-25,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a628b92a37db5834da3188049f9912fa @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fst(25,4-25,10)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (FStar.Vector.Base.raw_length @u2 @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a628b92a37db5834da3188049f9912fa @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a628b92a37db5834da3188049f9912fa))
  :named refinement_interpretation_Tm_refine_a628b92a37db5834da3188049f9912fa))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! (HasType Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fst(25,4-25,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a628b92a37db5834da3188049f9912fa))
  :named refinement_kinding_Tm_refine_a628b92a37db5834da3188049f9912fa))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(26,4-26,8); use=FStar.Vector.Base.fst(26,4-26,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (HasType
      (FStar.Vector.Base.hide @u0 @x1 @x2)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Vector.Base.hide @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.hide))
  :named typing_FStar.Vector.Base.hide))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(25,4-25,10); use=FStar.Vector.Base.fst(25,4-25,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)
      (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Vector.Base.reveal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.reveal))
  :named typing_FStar.Vector.Base.reveal))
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
(declare-fun uu___87 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(104,5-105,29); use=FStar.Vector.Base.fsti(104,5-104,10)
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










(declare-fun Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))
  :named refinement_kinding_Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
      (or
       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
       (=
        (FStar.Seq.Base.length @u2 @x3 @x1)
        (FStar.UInt32.v
         (FStar.UInt32.uint_to_t
          (FStar.Seq.Base.length @u2 @x3 (FStar.Vector.Base.reveal @u2 @x3 @x4 @x5)))))
       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
       (= (FStar.Seq.Base.length @u2 @x3 @x1) (FStar.UInt32.v @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))
  :named refinement_interpretation_Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))
; haseq for Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fst(21,14-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))
  :named haseqTm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2))






; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (forall (s: FStar.Seq.Base.seq a).
;       (FStar.Seq.Base.length s >= 0 ==>
;         FStar.Seq.Base.length s >= 0 \/ FStar.UInt.size (FStar.Seq.Base.length s) 32) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;           return_val == FStar.Seq.Base.length s ==>
;           (forall (any_result: Prims.nat).
;               FStar.Seq.Base.length (FStar.Vector.Base.reveal v) == any_result ==>
;               (FStar.Seq.Base.length (FStar.Vector.Base.reveal v) >= 0 ==>
;                 FStar.UInt.size (FStar.Seq.Base.length (FStar.Vector.Base.reveal v)) 32) /\
;               (forall (return_val: FStar.UInt.uint_t 32).
;                   return_val == FStar.Seq.Base.length (FStar.Vector.Base.reveal v) ==>
;                   FStar.Seq.Base.length (FStar.Vector.Base.reveal v) == return_val ==>
;                   (forall (pure_result: FStar.UInt32.t).
;                       FStar.UInt32.v pure_result =
;                       FStar.Seq.Base.length (FStar.Vector.Base.reveal v) ==>
;                       FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal v)) ==
;                       pure_result ==>
;                       (forall (any_result: FStar.UInt.uint_t 32).
;                           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                         v))) ==
;                           any_result ==>
;                           FStar.UInt.size (FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length
;                                         (FStar.Vector.Base.reveal v))))
;                             32 ==>
;                           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                         v))) >=
;                           0 \/
;                           FStar.UInt.size (FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length
;                                         (FStar.Vector.Base.reveal v))))
;                             32))))) /\
;       (~(FStar.Seq.Base.length s =
;           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal v)
;                 ))) ==>
;         (FStar.Seq.Base.length s >= 0 ==>
;           FStar.Seq.Base.length s >= 0 \/ FStar.UInt.size (FStar.Seq.Base.length s) 32) /\
;         (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;             return_val == FStar.Seq.Base.length s ==>
;             FStar.UInt.size (FStar.UInt32.v l) 32 ==>
;             FStar.UInt32.v l >= 0 \/ FStar.UInt.size (FStar.UInt32.v l) 32))) /\
;   (forall (any_result: Type).
;       s:
;       FStar.Seq.Base.seq a
;         { FStar.Seq.Base.length s =
;           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal v)
;                 )) \/ FStar.Seq.Base.length s = FStar.UInt32.v l } ==
;       any_result ==>
;       (forall (any_result:
;           s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s = FStar.Vector.Base.raw_length v}).
;           FStar.Vector.Base.reveal v == any_result ==>
;           (FStar.Seq.Base.length (FStar.Vector.Base.reveal v) = FStar.Vector.Base.raw_length v ==>
;             FStar.Seq.Base.length (FStar.Vector.Base.reveal v) < Prims.pow2 32) /\
;           (forall (return_val: s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s < Prims.pow2 32}).
;               return_val == FStar.Vector.Base.reveal v ==>
;               FStar.Vector.Base.reveal v == return_val ==>
;               (forall (any_result:
;                   FStar.Vector.Base.raw a
;                     (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal v)))).
;                   FStar.Vector.Base.hide (FStar.Vector.Base.reveal v) == any_result ==>
;                   (FStar.Seq.Base.length (FStar.Vector.Base.hide (FStar.Vector.Base.reveal v)) =
;                     FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                   v))) ==>
;                     FStar.Seq.Base.length (FStar.Vector.Base.hide (FStar.Vector.Base.reveal v)) =
;                     FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                   v))) \/
;                     FStar.Seq.Base.length (FStar.Vector.Base.hide (FStar.Vector.Base.reveal v)) =
;                     FStar.UInt32.v l) /\
;                   (forall (return_val:
;                       s:
;                       FStar.Seq.Base.seq a
;                         { FStar.Seq.Base.length s =
;                           FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                         v))) \/ FStar.Seq.Base.length s = FStar.UInt32.v l }).
;                       return_val == FStar.Vector.Base.hide (FStar.Vector.Base.reveal v) ==>
;                       FStar.Vector.Base.hide (FStar.Vector.Base.reveal v) == return_val ==>
;                       FStar.Seq.Base.length v = FStar.UInt32.v l ==>
;                       FStar.Seq.Base.length v =
;                       FStar.UInt32.v (FStar.UInt32.uint_to_t (FStar.Seq.Base.length (FStar.Vector.Base.reveal
;                                     v))) \/ FStar.Seq.Base.length v = FStar.UInt32.v l)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.hide_reveal’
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
   ;; def=FStar.Vector.Base.fsti(100,0-105,29); use=FStar.Vector.Base.fsti(100,0-105,29)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___87))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___87 @x0 @x1))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
      (and
       ;; def=FStar.Vector.Base.fsti(104,20-104,42); use=FStar.Vector.Base.fsti(104,20-104,42)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.Seq.Base.seq uu___87 @x0))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
            (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___87 @x0 @x4)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,24-21,34)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
             (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___87 @x0 @x4)) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
              (FStar.UInt.size (FStar.Seq.Base.length uu___87 @x0 @x4) (BoxInt 32)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(104,20-104,42)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(104,20-104,42)
               (= @x5 (FStar.Seq.Base.length uu___87 @x0 @x4)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(104,20-104,42)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.nat)
                  ;; def=FStar.UInt32.fsti(57,17-57,25); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (=
                   (FStar.Seq.Base.length uu___87 @x0 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                   @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (and
                  (implies
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
                   (>=
                    (BoxInt_proj_0
                     (FStar.Seq.Base.length
                      uu___87
                      @x0
                      (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                    (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,21-104,25)
                   (or
                    label_2
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                    (Valid
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                     (FStar.UInt.size
                      (FStar.Seq.Base.length
                       uu___87
                       @x0
                       (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                      (BoxInt 32)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (FStar.UInt.uint_t (BoxInt 32)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(104,20-104,42)
                      (=
                       @x7
                       (FStar.Seq.Base.length
                        uu___87
                        @x0
                        (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                      ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Vector.Base.fsti(104,20-104,42)
                      (=
                       (FStar.Seq.Base.length
                        uu___87
                        @x0
                        (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                       @x7))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fsti(104,20-104,42)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 (FStar.UInt32.t Dummy_value))
                         ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Vector.Base.fsti(104,20-104,42)
                         (=
                          (FStar.UInt32.v @x8)
                          (FStar.Seq.Base.length
                           uu___87
                           @x0
                           (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                         ;; def=FStar.UInt32.fsti(51,7-51,8); use=FStar.Vector.Base.fsti(104,20-104,42)
                         (=
                          (FStar.UInt32.uint_to_t
                           (FStar.Seq.Base.length
                            uu___87
                            @x0
                            (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                          @x8))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(104,20-104,42)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (FStar.UInt.uint_t (BoxInt 32)))
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                            (=
                             (FStar.UInt32.v
                              (FStar.UInt32.uint_to_t
                               (FStar.Seq.Base.length
                                uu___87
                                @x0
                                (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))))
                             @x9)
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                            (Valid
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                             (FStar.UInt.size
                              (FStar.UInt32.v
                               (FStar.UInt32.uint_to_t
                                (FStar.Seq.Base.length
                                 uu___87
                                 @x0
                                 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))))
                              (BoxInt 32))))
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
                           (or
                            label_3
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
                            (>=
                             (BoxInt_proj_0
                              (FStar.UInt32.v
                               (FStar.UInt32.uint_to_t
                                (FStar.Seq.Base.length
                                 uu___87
                                 @x0
                                 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))))
                             (BoxInt_proj_0 (BoxInt 0)))
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                            (Valid
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                             (FStar.UInt.size
                              (FStar.UInt32.v
                               (FStar.UInt32.uint_to_t
                                (FStar.Seq.Base.length
                                 uu___87
                                 @x0
                                 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))))
                              (BoxInt 32)))))
                          :qid @query.6)))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))
           (implies
            ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
            (not
             ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
             (=
              (FStar.Seq.Base.length uu___87 @x0 @x4)
              (FStar.UInt32.v
               (FStar.UInt32.uint_to_t
                (FStar.Seq.Base.length uu___87 @x0 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
            (and
             (implies
              ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
              (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___87 @x0 @x4)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,24-21,34)
              (or
               label_4
               ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
               (>=
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___87 @x0 @x4))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                (FStar.UInt.size (FStar.Seq.Base.length uu___87 @x0 @x4) (BoxInt 32)))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(104,20-104,42)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (= @x5 (FStar.Seq.Base.length uu___87 @x0 @x4))
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (Valid
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(21,37-21,44)
                (or
                 label_5
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (Valid
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))))
               :qid @query.7))))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(104,20-104,42)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_type uu___87))
           ;; def=Prims.fst(160,31-160,32); use=FStar.Vector.Base.fsti(104,20-104,42)
           (= (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 uu___87 @x0 @x1 @x2) @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(104,20-104,42)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_refine_a628b92a37db5834da3188049f9912fa uu___87 @x0 @x1 @x2))
              ;; def=FStar.Vector.Base.fsti(97,5-104,36); use=FStar.Vector.Base.fsti(104,21-104,36)
              (= (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
             (and
              (implies
               ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(104,26-104,36)
               (=
                (FStar.Seq.Base.length uu___87 @x0 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                (FStar.Vector.Base.raw_length uu___87 @x0 @x1 @x2))
               ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fsti(104,26-104,36)
               (or
                label_6
                ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fsti(104,26-104,36)
                (<
                 (BoxInt_proj_0
                  (FStar.Seq.Base.length uu___87 @x0 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                 (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(104,20-104,42)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed uu___87 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (= @x6 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                  ;; def=FStar.Vector.Base.fsti(97,5-104,36); use=FStar.Vector.Base.fsti(104,20-104,42)
                  (= (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2) @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(104,20-104,42)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType
                      @x7
                      (FStar.Vector.Base.raw
                       uu___87
                       @x0
                       (FStar.UInt32.uint_to_t
                        (FStar.Seq.Base.length
                         uu___87
                         @x0
                         (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))))
                     ;; def=FStar.Vector.Base.fst(21,14-21,44); use=FStar.Vector.Base.fsti(104,20-104,42)
                     (=
                      (FStar.Vector.Base.hide
                       uu___87
                       @x0
                       (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                      @x7))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(104,20-104,42)
                    (and
                     (implies
                      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,21-104,36)
                      (=
                       (FStar.Seq.Base.length
                        uu___87
                        @x0
                        (FStar.Vector.Base.hide
                         uu___87
                         @x0
                         (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                       (FStar.UInt32.v
                        (FStar.UInt32.uint_to_t
                         (FStar.Seq.Base.length
                          uu___87
                          @x0
                          (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))))
                      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,21-104,36)
                      (or
                       label_7
                       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,21-104,36)
                       (=
                        (FStar.Seq.Base.length
                         uu___87
                         @x0
                         (FStar.Vector.Base.hide
                          uu___87
                          @x0
                          (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                        (FStar.UInt32.v
                         (FStar.UInt32.uint_to_t
                          (FStar.Seq.Base.length
                           uu___87
                           @x0
                           (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))))
                       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,21-104,36)
                       (=
                        (FStar.Seq.Base.length
                         uu___87
                         @x0
                         (FStar.Vector.Base.hide
                          uu___87
                          @x0
                          (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                        (FStar.UInt32.v @x1))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(104,20-104,42)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (Tm_refine_6f2cf6657d4b2e6d4d83d10e2f48efd2 uu___87 @x0 @x1 @x2))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(104,20-104,42)
                         (=
                          @x8
                          (FStar.Vector.Base.hide
                           uu___87
                           @x0
                           (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Base.fsti(104,20-104,42)
                         (=
                          (FStar.Vector.Base.hide
                           uu___87
                           @x0
                           (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                          @x8)
                         ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,40-104,41)
                         (= (FStar.Seq.Base.length uu___87 @x0 @x2) (FStar.UInt32.v @x1)))
                        ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,40-104,41)
                        (or
                         label_8
                         ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,40-104,41)
                         (=
                          (FStar.Seq.Base.length uu___87 @x0 @x2)
                          (FStar.UInt32.v
                           (FStar.UInt32.uint_to_t
                            (FStar.Seq.Base.length
                             uu___87
                             @x0
                             (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2)))))
                         ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fsti(104,40-104,41)
                         (= (FStar.Seq.Base.length uu___87 @x0 @x2) (FStar.UInt32.v @x1))))
                       :qid @query.12))))
                   :qid @query.11)))
                :qid @query.10))))
            :qid @query.9)))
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

; QUERY ID: (FStar.Vector.Base.hide_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; universe local constant
(declare-fun uu___87 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.hide (FStar.Vector.Base.reveal v) == v ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let hide_reveal’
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
       (HasType @x0 (Tm_type uu___87))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___87 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(27,26-27,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(104,20-104,42); use=FStar.Vector.Base.fst(27,26-27,28)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(104,20-104,42); use=FStar.Vector.Base.fst(27,26-27,28)
               (=
                (FStar.Vector.Base.hide uu___87 @x0 (FStar.Vector.Base.reveal uu___87 @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(27,26-27,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(27,26-27,28)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(27,26-27,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(27,26-27,28)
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

; QUERY ID: (FStar.Vector.Base.hide_reveal, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Vector.Base.hide_reveal
;;; Fact-ids: Name FStar.Vector.Base.hide_reveal; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     ;; def=FStar.Vector.Base.fsti(104,20-104,42); use=FStar.Vector.Base.fst(27,4-27,15)
     (= (FStar.Vector.Base.hide @u0 @x1 (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)) @x3))
    :pattern ((FStar.Vector.Base.reveal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Vector.Base.hide_reveal))
  :named lemma_FStar.Vector.Base.hide_reveal))
(push) ;; push{1
; universe local constant
(declare-fun uu___89 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(110,5-111,27); use=FStar.Vector.Base.fsti(110,5-110,10)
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
(declare-fun Tm_refine_24970a7a15620d14058e33a7aea06299 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_24970a7a15620d14058e33a7aea06299 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_24970a7a15620d14058e33a7aea06299 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_24970a7a15620d14058e33a7aea06299))
  :named refinement_kinding_Tm_refine_24970a7a15620d14058e33a7aea06299))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_24970a7a15620d14058e33a7aea06299 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(110,20-110,42)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x1)
       (FStar.Vector.Base.raw_length
        @u2
        @x3
        (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u2 @x3 @x4))
        (FStar.Vector.Base.hide @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_24970a7a15620d14058e33a7aea06299 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_24970a7a15620d14058e33a7aea06299))
  :named refinement_interpretation_Tm_refine_24970a7a15620d14058e33a7aea06299))
; haseq for Tm_refine_24970a7a15620d14058e33a7aea06299
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_24970a7a15620d14058e33a7aea06299 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_24970a7a15620d14058e33a7aea06299 @u0 @x1 @x2))))
    :qid haseqTm_refine_24970a7a15620d14058e33a7aea06299))
  :named haseqTm_refine_24970a7a15620d14058e33a7aea06299))
(declare-fun Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,11-109,35); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))
  :named refinement_kinding_Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,11-109,35); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(93,21-109,35); use=FStar.Vector.Base.fsti(110,20-110,42)
      (or
       ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(110,21-110,27)
       (=
        (FStar.Seq.Base.length @u2 @x3 @x1)
        (FStar.Vector.Base.raw_length
         @u2
         @x3
         (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u2 @x3 @x4))
         (FStar.Vector.Base.hide @u2 @x3 @x4)))
       ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fsti(110,40-110,41)
       (<
        (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
        (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))
  :named refinement_interpretation_Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))
; haseq for Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,11-109,35); use=FStar.Vector.Base.fsti(110,20-110,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 @u0 @x1 @x2))))
    :qid haseqTm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))
  :named haseqTm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2))

; Encoding query formula : forall (a: Type)
;   (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s < Prims.pow2 32})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (forall (s: FStar.Seq.Base.seq a).
;       Prims.hasEq Prims.nat /\
;       (forall (any_result: Type0).
;           Prims.nat == any_result ==>
;           FStar.Seq.Base.length s >= 0 ==> FStar.UInt.size (FStar.Seq.Base.length s) 32)) /\
;   (forall (any_result: Type).
;       s:
;       FStar.Seq.Base.seq a
;         { FStar.Seq.Base.length s = FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) \/
;           FStar.Seq.Base.length s < Prims.pow2 32 } ==
;       any_result ==>
;       (FStar.Seq.Base.length s >= 0 ==> FStar.UInt.size (FStar.Seq.Base.length s) 32) /\
;       (forall (return_val: FStar.UInt.uint_t 32).
;           return_val == FStar.Seq.Base.length s ==>
;           (forall (pure_result: FStar.UInt32.t).
;               FStar.UInt32.v pure_result = FStar.Seq.Base.length s ==>
;               FStar.UInt32.uint_to_t (FStar.Seq.Base.length s) == pure_result ==>
;               (forall (any_result:
;                   s:
;                   FStar.Seq.Base.seq a
;                     { FStar.Seq.Base.length s =
;                       FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) }).
;                   FStar.Vector.Base.reveal (FStar.Vector.Base.hide s) == any_result ==>
;                   (FStar.Seq.Base.length (FStar.Vector.Base.reveal (FStar.Vector.Base.hide s)) =
;                     FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) ==>
;                     FStar.Seq.Base.length (FStar.Vector.Base.reveal (FStar.Vector.Base.hide s)) =
;                     FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) \/
;                     FStar.Seq.Base.length (FStar.Vector.Base.reveal (FStar.Vector.Base.hide s)) <
;                     Prims.pow2 32) /\
;                   (forall (return_val:
;                       s:
;                       FStar.Seq.Base.seq a
;                         { FStar.Seq.Base.length s =
;                           FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) \/
;                           FStar.Seq.Base.length s < Prims.pow2 32 }).
;                       return_val == FStar.Vector.Base.reveal (FStar.Vector.Base.hide s) ==>
;                       FStar.Vector.Base.reveal (FStar.Vector.Base.hide s) == return_val ==>
;                       FStar.Seq.Base.length s < Prims.pow2 32 ==>
;                       FStar.Seq.Base.length s =
;                       FStar.Vector.Base.raw_length (FStar.Vector.Base.hide s) \/
;                       FStar.Seq.Base.length s < Prims.pow2 32)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_hide’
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
   ;; def=FStar.Vector.Base.fsti(107,0-111,27); use=FStar.Vector.Base.fsti(107,0-111,27)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___89))
       (HasType @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed uu___89 @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(110,20-110,42)
      (and
       ;; def=FStar.Vector.Base.fsti(110,20-110,42); use=FStar.Vector.Base.fsti(110,20-110,42)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (FStar.Seq.Base.seq uu___89 @x0))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(110,20-110,42)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(110,21-110,27)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(110,21-110,27)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Vector.Base.fsti(110,21-110,27)
             (Prims.hasEq U_zero Prims.nat)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(110,20-110,42)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,31-556,32); use=FStar.Vector.Base.fsti(110,20-110,42)
               (= Prims.nat @x4)
               ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(110,21-110,27)
               (>=
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___89 @x0 @x1))
                (BoxInt_proj_0 (BoxInt 0))))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,21-110,27)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,21-110,27)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,21-110,27)
                (FStar.UInt.size (FStar.Seq.Base.length uu___89 @x0 @x1) (BoxInt 32)))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(110,20-110,42)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_type uu___89))
           ;; def=Prims.fst(160,31-160,32); use=FStar.Vector.Base.fsti(110,20-110,42)
           (= (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 uu___89 @x0 @x1) @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(110,20-110,42)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(110,29-110,33)
            (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___89 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,29-110,33)
            (or
             label_3
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,29-110,33)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(110,29-110,33)
              (FStar.UInt.size (FStar.Seq.Base.length uu___89 @x0 @x1) (BoxInt 32)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(110,20-110,42)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.UInt.uint_t (BoxInt 32)))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(110,20-110,42)
               (= @x4 (FStar.Seq.Base.length uu___89 @x0 @x1)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fsti(110,29-110,33)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.UInt32.t Dummy_value))
                  ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Vector.Base.fsti(110,29-110,33)
                  (= (FStar.UInt32.v @x5) (FStar.Seq.Base.length uu___89 @x0 @x1))
                  ;; def=FStar.Vector.Base.fsti(91,6-98,45); use=FStar.Vector.Base.fsti(110,20-110,42)
                  (= (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1)) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(110,20-110,42)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Tm_refine_24970a7a15620d14058e33a7aea06299 uu___89 @x0 @x1))
                     ;; def=FStar.Vector.Base.fsti(93,11-110,36); use=FStar.Vector.Base.fsti(110,20-110,42)
                     (=
                      (FStar.Vector.Base.reveal
                       uu___89
                       @x0
                       (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                       (FStar.Vector.Base.hide uu___89 @x0 @x1))
                      @x6))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(110,20-110,42)
                    (and
                     (implies
                      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(110,21-110,36)
                      (=
                       (FStar.Seq.Base.length
                        uu___89
                        @x0
                        (FStar.Vector.Base.reveal
                         uu___89
                         @x0
                         (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                         (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                       (FStar.Vector.Base.raw_length
                        uu___89
                        @x0
                        (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                        (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                      ;; def=FStar.Vector.Base.fsti(93,21-109,35); use=FStar.Vector.Base.fsti(110,21-110,36)
                      (or
                       label_4
                       ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(110,21-110,27)
                       (=
                        (FStar.Seq.Base.length
                         uu___89
                         @x0
                         (FStar.Vector.Base.reveal
                          uu___89
                          @x0
                          (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                          (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                        (FStar.Vector.Base.raw_length
                         uu___89
                         @x0
                         (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                         (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                       ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fsti(110,21-110,36)
                       (<
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length
                          uu___89
                          @x0
                          (FStar.Vector.Base.reveal
                           uu___89
                           @x0
                           (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                           (FStar.Vector.Base.hide uu___89 @x0 @x1))))
                        (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(110,20-110,42)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Tm_refine_4a1c49037cfa4929fb4a9cf24ae78eb2 uu___89 @x0 @x1))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(110,20-110,42)
                         (=
                          @x7
                          (FStar.Vector.Base.reveal
                           uu___89
                           @x0
                           (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                           (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Base.fsti(110,20-110,42)
                         (=
                          (FStar.Vector.Base.reveal
                           uu___89
                           @x0
                           (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                           (FStar.Vector.Base.hide uu___89 @x0 @x1))
                          @x7)
                         ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fsti(110,40-110,41)
                         (<
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___89 @x0 @x1))
                          (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))
                        ;; def=FStar.Vector.Base.fsti(93,21-109,35); use=FStar.Vector.Base.fsti(110,40-110,41)
                        (or
                         label_5
                         ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(110,40-110,41)
                         (=
                          (FStar.Seq.Base.length uu___89 @x0 @x1)
                          (FStar.Vector.Base.raw_length
                           uu___89
                           @x0
                           (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                           (FStar.Vector.Base.hide uu___89 @x0 @x1)))
                         ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fsti(110,40-110,41)
                         (<
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___89 @x0 @x1))
                          (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
                       :qid @query.7))))
                   :qid @query.6)))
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

; QUERY ID: (FStar.Vector.Base.reveal_hide, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___89 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s < Prims.pow2 32}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.reveal (FStar.Vector.Base.hide s) == s ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_hide’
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
      (and
       (HasType @x0 (Tm_type uu___89))
       (HasType @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed uu___89 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(28,23-28,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(110,20-110,42); use=FStar.Vector.Base.fst(28,23-28,25)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(110,20-110,42); use=FStar.Vector.Base.fst(28,23-28,25)
               (=
                (FStar.Vector.Base.reveal
                 uu___89
                 @x0
                 (FStar.UInt32.uint_to_t (FStar.Seq.Base.length uu___89 @x0 @x1))
                 (FStar.Vector.Base.hide uu___89 @x0 @x1))
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(28,23-28,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(28,23-28,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(28,23-28,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(28,23-28,25)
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

; QUERY ID: (FStar.Vector.Base.reveal_hide, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Vector.Base.equal (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_d2a69654af44122e9611da73f4652380 (Universe Term) Term)
; Equation for FStar.Vector.Base.equal
;;; Fact-ids: Name FStar.Vector.Base.equal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(114,4-114,9); use=FStar.Vector.Base.fsti(114,4-114,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Base.equal
      @u0
      @x1
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Vector.Base.equal))
  :named equation_FStar.Vector.Base.equal))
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
; haseq for Tm_refine_d2a69654af44122e9611da73f4652380
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fst(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1))))
    :qid haseqTm_refine_d2a69654af44122e9611da73f4652380))
  :named haseqTm_refine_d2a69654af44122e9611da73f4652380))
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
; Lemma: FStar.Vector.Base.reveal_hide
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1)))
     ;; def=FStar.Vector.Base.fsti(110,20-110,42); use=FStar.Vector.Base.fst(28,4-28,15)
     (=
      (FStar.Vector.Base.reveal
       @u0
       @x1
       (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u0 @x1 @x2))
       (FStar.Vector.Base.hide @u0 @x1 @x2))
      @x2))
    :pattern ((FStar.Vector.Base.hide @u0 @x1 @x2))
    :qid lemma_FStar.Vector.Base.reveal_hide))
  :named lemma_FStar.Vector.Base.reveal_hide))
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
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fst(28,4-28,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2a69654af44122e9611da73f4652380 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fst(28,4-28,15)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2a69654af44122e9611da73f4652380 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d2a69654af44122e9611da73f4652380))
  :named refinement_interpretation_Tm_refine_d2a69654af44122e9611da73f4652380))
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
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fst(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d2a69654af44122e9611da73f4652380))
  :named refinement_kinding_Tm_refine_d2a69654af44122e9611da73f4652380))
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
;;; Fact-ids: Name FStar.Vector.Base.equal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(114,4-114,9); use=FStar.Vector.Base.fsti(114,4-114,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Vector.Base.equal))
  :named typing_FStar.Vector.Base.equal))
(push) ;; push{1
; universe local constant
(declare-fun uu___55 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l)
;   (v2: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Vector.Base.equal v1 v2 /\ (forall (pure_result: Prims.unit). v1 == v2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extensionality’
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
       (HasType @x0 (Tm_type uu___55))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___55 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.raw uu___55 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Vector.Base.fsti(123,21-123,34); use=FStar.Vector.Base.fst(31,33-31,35)
          (Valid
           ;; def=FStar.Vector.Base.fsti(123,21-123,34); use=FStar.Vector.Base.fst(31,33-31,35)
           (FStar.Vector.Base.equal uu___55 @x0 @x1 @x2 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(31,33-31,35)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(124,19-124,29); use=FStar.Vector.Base.fst(31,33-31,35)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(124,19-124,29); use=FStar.Vector.Base.fst(31,33-31,35)
               (= @x2 @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(31,33-31,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(31,33-31,35)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(31,33-31,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(31,33-31,35)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Vector.Base.extensionality, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.init (Universe Term Term Term) Term)
; i: Prims.nat{i < len} -> a
(declare-fun Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 (Term Term Universe) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___35 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named refinement_kinding_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Vector.Base.fsti(146,24-146,35); use=FStar.Vector.Base.fst(41,4-41,8)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x2)))
    :qid refinement_interpretation_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named refinement_interpretation_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; haseq for Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0))))
    :qid haseqTm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named haseqTm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; i: nat{i < U32.v l} -> a
(declare-fun Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 (Term Term Universe) Term)
; kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,11)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
  :named kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x2 @x3 @u4)))
    :qid FStar.Vector.Base_pre_typing_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
  :named FStar.Vector.Base_pre_typing_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
; interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x2 @u3))
     (and
      ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,11)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x2 @u3)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
  :named FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))

; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (contents: (i: Prims.nat{i < FStar.UInt32.v l} -> a)).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt32.v l) 32 ==> FStar.UInt32.v l >= 0) /\
;   (forall (return_val: Prims.nat).
;       return_val == FStar.UInt32.v l ==>
;       (forall (any_result: FStar.Seq.Base.seq a).
;           FStar.Seq.Base.init (FStar.UInt32.v l) contents == any_result ==>
;           FStar.Seq.Base.length (FStar.Seq.Base.init (FStar.UInt32.v l) contents) = FStar.UInt32.v l
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let init’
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
       (HasType @x0 (Tm_type uu___35))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x0 uu___35)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fst(41,25-41,52)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(41,34-41,43)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(41,34-41,43)
         (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(41,34-41,43)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(41,34-41,43)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fst(41,25-41,52)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fst(41,25-41,52)
           (= @x3 (FStar.UInt32.v @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fst(41,25-41,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.Seq.Base.seq uu___35 @x0))
              ;; def=FStar.Vector.Base.fsti(147,9-147,18); use=FStar.Vector.Base.fst(41,25-41,52)
              (= (FStar.Seq.Base.init uu___35 @x0 (FStar.UInt32.v @x1) @x2) @x4))
             ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(41,25-41,52)
             (or
              label_2
              ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(41,25-41,52)
              (=
               (FStar.Seq.Base.length
                uu___35
                @x0
                (FStar.Seq.Base.init uu___35 @x0 (FStar.UInt32.v @x1) @x2))
               (FStar.UInt32.v @x1))))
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

; QUERY ID: (FStar.Vector.Base.init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.index_t (Universe Term Term Term) Term)
(declare-fun Tm_refine_f3080e81a4dd93e82001f564d4804c78 (Term) Term)
; Equation for FStar.Vector.Base.index_t
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(138,4-138,11); use=FStar.Vector.Base.fsti(138,4-138,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3)
     (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2))
    :pattern ((FStar.Vector.Base.index_t @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.index_t))
  :named equation_FStar.Vector.Base.index_t))
; haseq for Tm_refine_f3080e81a4dd93e82001f564d4804c78
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0))))
    :qid haseqTm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named haseqTm_refine_f3080e81a4dd93e82001f564d4804c78))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(139,12-139,29); use=FStar.Vector.Base.fsti(139,12-139,29)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2)))
    :qid refinement_interpretation_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named refinement_interpretation_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named refinement_kinding_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(138,4-138,11); use=FStar.Vector.Base.fsti(138,4-138,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((FStar.Vector.Base.index_t @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.index_t))
  :named typing_FStar.Vector.Base.index_t))
(push) ;; push{1
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v i) 32 ==>
;   FStar.UInt32.v i >= 0 /\ FStar.UInt32.v i < FStar.Seq.Base.length v
; Context: While encoding a query
; While typechecking the top-level declaration ‘let index’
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
       (HasType @x0 (Tm_type uu___26))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___26 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___26 @x0 @x1 @x2))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(44,34-44,43)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(44,34-44,43)
        (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fst(44,34-44,43)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(44,34-44,43)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(44,34-44,43)
        (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fst(44,34-44,43)
       (or
        label_2
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fst(44,34-44,43)
        (<
         (BoxInt_proj_0 (FStar.UInt32.v @x3))
         (BoxInt_proj_0 (FStar.Seq.Base.length uu___26 @x0 @x2))))))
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

; QUERY ID: (FStar.Vector.Base.index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.upd (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0817137556c8403efcddf9d82e1767c5 (Universe Term Term) Term)
; haseq for Tm_refine_0817137556c8403efcddf9d82e1767c5
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
  :named haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
; Lemma: FStar.Seq.Base.lemma_len_upd
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x2 @x1)))
     ;; def=FStar.Seq.Base.fsti(119,11-119,42); use=FStar.Seq.Base.fsti(119,11-119,42)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3))
      (FStar.Seq.Base.length @u0 @x1 @x4)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_upd))
  :named lemma_FStar.Seq.Base.lemma_len_upd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x4))
      ;; def=FStar.Seq.Base.fsti(117,54-117,66); use=FStar.Seq.Base.fsti(117,54-117,66)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,4-56,7); use=FStar.Seq.Base.fsti(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.upd))
  :named typing_FStar.Seq.Base.upd))
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v)
;   (x: a).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt32.v i) 32 ==>
;     FStar.UInt32.v i >= 0 /\ FStar.UInt32.v i < FStar.Seq.Base.length v) /\
;   (forall (return_val: n: Prims.nat{n < FStar.Seq.Base.length v}).
;       return_val == FStar.UInt32.v i ==>
;       (forall (any_result: FStar.Seq.Base.seq a).
;           FStar.Seq.Base.upd v (FStar.UInt32.v i) x == any_result ==>
;           FStar.Seq.Base.length (FStar.Seq.Base.upd v (FStar.UInt32.v i) x) = FStar.UInt32.v l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let update’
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
       (HasType @x0 (Tm_type uu___33))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___33 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___33 @x0 @x1 @x2))
       (HasType @x4 @x0))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fst(48,25-48,46)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(48,35-48,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(48,35-48,44)
         (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32)))
        ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fst(48,35-48,44)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(48,35-48,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(48,35-48,44)
          (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fst(48,35-48,44)
         (or
          label_2
          ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fst(48,35-48,44)
          (<
           (BoxInt_proj_0 (FStar.UInt32.v @x3))
           (BoxInt_proj_0 (FStar.Seq.Base.length uu___33 @x0 @x2))))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fst(48,25-48,46)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___33 @x0 @x2))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fst(48,25-48,46)
           (= @x5 (FStar.UInt32.v @x3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fst(48,25-48,46)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.Seq.Base.seq uu___33 @x0))
              ;; def=FStar.Vector.Base.fsti(170,9-170,18); use=FStar.Vector.Base.fst(48,25-48,46)
              (= (FStar.Seq.Base.upd uu___33 @x0 @x2 (FStar.UInt32.v @x3) @x4) @x6))
             ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(48,25-48,46)
             (or
              label_3
              ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(48,25-48,46)
              (=
               (FStar.Seq.Base.length
                uu___33
                @x0
                (FStar.Seq.Base.upd uu___33 @x0 @x2 (FStar.UInt32.v @x3) @x4))
               (FStar.UInt32.v @x1))))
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

; QUERY ID: (FStar.Vector.Base.update, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x5 @x4))
      ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(184,17-184,50)
      (Valid
       ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(184,17-184,50)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; haseq for Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x3 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1)
;   (v2: FStar.Vector.Base.raw a l2 {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32}).
;   FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.append’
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
   ;; def=FStar.Vector.Base.fsti(179,0-185,31); use=FStar.Vector.Base.fsti(179,0-185,31)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___74))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (FStar.Vector.Base.raw uu___74 @x0 @x1))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___74 @x1 @x2 @x0)))
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(185,24-185,26)
      (or
       label_1
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(185,24-185,26)
       (Valid
        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(185,24-185,26)
        (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)) (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.UInt32.add (Term Term) Term)
(declare-fun Tm_refine_709aff84c75b0fff77dcbf3b529649dd (Term Term) Term)
; haseq for Tm_refine_709aff84c75b0fff77dcbf3b529649dd
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1))))
    :qid haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.UInt32.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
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
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,4-87,7); use=FStar.UInt32.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.add @x0 @x1) (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
    :pattern ((FStar.UInt32.add @x0 @x1))
    :qid typing_FStar.UInt32.add))
  :named typing_FStar.UInt32.add))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x5 @x4))
      ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fst(52,4-52,10)
      (Valid
       ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fst(52,4-52,10)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; haseq for Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x3 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))

; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1)
;   (v2: FStar.Vector.Base.raw a l2 {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32}).
;   (* - Could not prove post-condition *)
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) = FStar.UInt32.v (FStar.UInt32.add l1 l2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let append’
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
       (HasType @x0 (Tm_type uu___74))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (FStar.Vector.Base.raw uu___74 @x0 @x1))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___74 @x1 @x2 @x0)))
      ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(52,30-52,46)
      (or
       label_1
       ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(52,30-52,46)
       (=
        (FStar.Seq.Base.length uu___74 @x0 (FStar.Seq.Base.append uu___74 @x0 @x3 @x4))
        (FStar.UInt32.v (FStar.UInt32.add @x1 @x2)))))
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

; QUERY ID: (FStar.Vector.Base.append, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___84 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_106e462027263d0b45b481cd5a03bbe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fsti(199,18-199,28)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fsti(199,32-199,42)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; haseq for Tm_refine_106e462027263d0b45b481cd5a03bbe6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1))))
    :qid haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.len_t)
;   (j:
;   FStar.Vector.Base.len_t
;     {FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.UInt32.v l}).
;   FStar.UInt.size (FStar.UInt32.v j - FStar.UInt32.v i) 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.sub’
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
   ;; def=FStar.Vector.Base.fsti(194,0-200,29); use=FStar.Vector.Base.fsti(194,0-200,29)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___84))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___84 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x4 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x3 @x1)))
      ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(200,23-200,25)
      (or
       label_1
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(200,23-200,25)
       (Valid
        ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(200,23-200,25)
        (FStar.UInt.size
         (Prims.op_Subtraction (FStar.UInt32.v @x4) (FStar.UInt32.v @x3))
         (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt32.sub (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_aa4b3d268075d84252df525db1f85524 (Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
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
; haseq for Tm_refine_aa4b3d268075d84252df525db1f85524
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1))))
    :qid haseqTm_refine_aa4b3d268075d84252df525db1f85524))
  :named haseqTm_refine_aa4b3d268075d84252df525db1f85524))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt32.fsti(117,21-117,36)
      (= (Prims.op_Subtraction (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,4-115,7); use=FStar.UInt32.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
      (Valid
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
       (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.sub @x0 @x1) (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
    :pattern ((FStar.UInt32.sub @x0 @x1))
    :qid typing_FStar.UInt32.sub))
  :named typing_FStar.UInt32.sub))
(push) ;; push{1
; universe local constant
(declare-fun uu___84 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_106e462027263d0b45b481cd5a03bbe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fst(56,4-56,7)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fst(56,4-56,7)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; haseq for Tm_refine_106e462027263d0b45b481cd5a03bbe6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1))))
    :qid haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
(declare-fun Tm_refine_5868b531cf238aeeb475de95590b2e81 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Vector.Base.fst(56,26-56,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5868b531cf238aeeb475de95590b2e81))
  :named refinement_kinding_Tm_refine_5868b531cf238aeeb475de95590b2e81))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Vector.Base.fst(56,26-56,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.UInt32.v @x3) @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5868b531cf238aeeb475de95590b2e81))
  :named refinement_interpretation_Tm_refine_5868b531cf238aeeb475de95590b2e81))
; haseq for Tm_refine_5868b531cf238aeeb475de95590b2e81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Vector.Base.fst(56,26-56,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5868b531cf238aeeb475de95590b2e81 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5868b531cf238aeeb475de95590b2e81))
  :named haseqTm_refine_5868b531cf238aeeb475de95590b2e81))

; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.len_t)
;   (j:
;   FStar.Vector.Base.len_t
;     {FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.UInt32.v l}).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size (FStar.UInt32.v i) 32 ==> FStar.UInt32.v i >= 0) /\
;   (forall (return_val: Prims.nat).
;       return_val == FStar.UInt32.v i ==>
;       (FStar.UInt.size (FStar.UInt32.v j) 32 ==>
;         FStar.UInt32.v j >= 0 /\
;         FStar.UInt32.v i <= FStar.UInt32.v j && FStar.UInt32.v j <= FStar.Seq.Base.length v) /\
;       (forall (return_val: j: Prims.nat{FStar.UInt32.v i <= j && j <= FStar.Seq.Base.length v}).
;           return_val == FStar.UInt32.v j ==>
;           (forall (any_result: FStar.Seq.Base.seq a).
;               FStar.Seq.Base.slice v (FStar.UInt32.v i) (FStar.UInt32.v j) == any_result ==>
;               FStar.Seq.Base.length (FStar.Seq.Base.slice v (FStar.UInt32.v i) (FStar.UInt32.v j)) =
;               FStar.UInt32.v (FStar.UInt32.sub j i))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub’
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
       (HasType @x0 (Tm_type uu___84))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___84 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x4 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x3 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fst(56,22-56,53)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(56,34-56,43)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(56,34-56,43)
         (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(56,34-56,43)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(56,34-56,43)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fst(56,22-56,53)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fst(56,22-56,53)
           (= @x5 (FStar.UInt32.v @x3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fst(56,22-56,53)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(56,44-56,53)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fst(56,44-56,53)
             (FStar.UInt.size (FStar.UInt32.v @x4) (BoxInt 32)))
            ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Vector.Base.fst(56,44-56,53)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(56,44-56,53)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fst(56,44-56,53)
              (>= (BoxInt_proj_0 (FStar.UInt32.v @x4)) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=FStar.Vector.Base.fst(56,44-56,53); use=FStar.Vector.Base.fst(56,44-56,53)
             (or
              label_3
              (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))))
             ;; def=FStar.Vector.Base.fst(56,44-56,53); use=FStar.Vector.Base.fst(56,44-56,53)
             (or
              label_4
              (BoxBool_proj_0
               (Prims.op_LessThanOrEqual
                (FStar.UInt32.v @x4)
                (FStar.Seq.Base.length uu___84 @x0 @x2))))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fst(56,22-56,53)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_refine_5868b531cf238aeeb475de95590b2e81 uu___84 @x3 @x0 @x2))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fst(56,22-56,53)
               (= @x6 (FStar.UInt32.v @x4)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fst(56,22-56,53)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (FStar.Seq.Base.seq uu___84 @x0))
                  ;; def=FStar.Vector.Base.fsti(200,9-200,29); use=FStar.Vector.Base.fst(56,22-56,53)
                  (=
                   (FStar.Seq.Base.slice uu___84 @x0 @x2 (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                   @x7))
                 ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(56,22-56,53)
                 (or
                  label_5
                  ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(56,22-56,53)
                  (=
                   (FStar.Seq.Base.length
                    uu___84
                    @x0
                    (FStar.Seq.Base.slice uu___84 @x0 @x2 (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)))
                   (FStar.UInt32.v (FStar.UInt32.sub @x4 @x3)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Vector.Base.sub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.init (Universe Term Term Term) Term)
; i: nat{i < U32.v l} -> a
(declare-fun Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 (Term Term Universe) Term)
(declare-fun Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 (Term) Term)
; interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(144,5-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x2 @u3))
     (and
      ;; def=FStar.Vector.Base.fsti(144,5-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x2 @u3)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
  :named FStar.Vector.Base_interpretation_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
; Equation for FStar.Vector.Base.init
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(41,4-41,8); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Base.init @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.init @u0 @x1 (FStar.UInt32.v @x2) @x3))
    :pattern ((FStar.Vector.Base.init @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.init))
  :named equation_FStar.Vector.Base.init))
; haseq for Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0))))
    :qid haseqTm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named haseqTm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(144,5-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
  :named kinding_Tm_arrow_de88348243e74f1b9dbaee6cf93694a8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Vector.Base.fsti(146,24-146,35); use=FStar.Vector.Base.fst(41,4-41,8)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x2)))
    :qid refinement_interpretation_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named refinement_interpretation_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(146,16-146,37); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
  :named refinement_kinding_Tm_refine_1dff1edeebf3475c72da4da95fdfe2d7))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.init; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(41,4-41,8); use=FStar.Vector.Base.fst(41,4-41,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x2 @x1 @u0)))
     (HasType (FStar.Vector.Base.init @u0 @x1 @x2 @x3) (FStar.Vector.Base.raw @u0 @x1 @x2)))
    :pattern ((FStar.Vector.Base.init @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.init))
  :named typing_FStar.Vector.Base.init))
(push) ;; push{1
; universe local constant
(declare-fun uu___115 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(211,5-213,30); use=FStar.Vector.Base.fsti(211,5-211,10)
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
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (contents: (i: Prims.nat{i < FStar.UInt32.v l} -> a))
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Seq.Base.seq a).
;     FStar.Vector.Base.reveal (FStar.Vector.Base.init l contents) == any_result ==>
;     FStar.UInt.size (FStar.UInt32.v l) 32 ==> FStar.UInt32.v l >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_init’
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
   ;; def=FStar.Vector.Base.fsti(207,0-213,30); use=FStar.Vector.Base.fsti(207,0-213,30)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___115))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x0 uu___115))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(212,13-212,70)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Seq.Base.seq uu___115 @x0))
          ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Base.fsti(212,13-212,70)
          (=
           (FStar.Vector.Base.reveal uu___115 @x0 @x1 (FStar.Vector.Base.init uu___115 @x0 @x1 @x2))
           @x4)
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(212,51-212,60)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(212,51-212,60)
           (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(212,51-212,60)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(212,51-212,60)
          (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Vector.Base.reveal_init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___115 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (contents: (i: Prims.nat{i < FStar.UInt32.v l} -> a)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.reveal (FStar.Vector.Base.init l contents) ==
;         FStar.Seq.Base.init (FStar.UInt32.v l) contents ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_init’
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
       (HasType @x0 (Tm_type uu___115))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (Tm_arrow_de88348243e74f1b9dbaee6cf93694a8 @x1 @x0 uu___115)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(62,32-62,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(212,13-212,70); use=FStar.Vector.Base.fst(62,32-62,34)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(212,13-212,70); use=FStar.Vector.Base.fst(62,32-62,34)
               (=
                (FStar.Vector.Base.reveal
                 uu___115
                 @x0
                 @x1
                 (FStar.Vector.Base.init uu___115 @x0 @x1 @x2))
                (FStar.Seq.Base.init uu___115 @x0 (FStar.UInt32.v @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(62,32-62,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(62,32-62,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(62,32-62,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(62,32-62,34)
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

; QUERY ID: (FStar.Vector.Base.reveal_init, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___99 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(220,5-222,20); use=FStar.Vector.Base.fsti(220,5-220,10)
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
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Seq.Base.seq a).
;     FStar.Vector.Base.reveal v == any_result ==>
;     FStar.UInt.size (FStar.UInt32.v i) 32 ==>
;     FStar.UInt32.v i >= 0 /\ FStar.UInt32.v i < FStar.Seq.Base.length (FStar.Vector.Base.reveal v)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_index’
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
   ;; def=FStar.Vector.Base.fsti(215,0-222,20); use=FStar.Vector.Base.fsti(215,0-222,20)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___99))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___99 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___99 @x0 @x1 @x2))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(221,13-221,54)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Seq.Base.seq uu___99 @x0))
          ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Vector.Base.fsti(221,13-221,54)
          (= (FStar.Vector.Base.reveal uu___99 @x0 @x1 @x2) @x5)
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(221,44-221,53)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(221,44-221,53)
           (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fsti(221,44-221,53)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(221,44-221,53)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(221,44-221,53)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fsti(221,44-221,53)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Vector.Base.fsti(221,44-221,53)
           (<
            (BoxInt_proj_0 (FStar.UInt32.v @x3))
            (BoxInt_proj_0
             (FStar.Seq.Base.length uu___99 @x0 (FStar.Vector.Base.reveal uu___99 @x0 @x1 @x2)))))))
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

; QUERY ID: (FStar.Vector.Base.reveal_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.index (Universe Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.index@tok (Universe) Term)
; v: raw a l -> i: index_t v -> a
(declare-fun Tm_arrow_e2aba330061f43543fb71634e89ad571 (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Vector.Base.op_String_Access; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_e3cf3ec8ee6c1b3c070e4960d5c2b925))
  :named @kick_partial_app_e3cf3ec8ee6c1b3c070e4960d5c2b925))
; interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u1))
     (and
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x5 (FStar.Vector.Base.index_t @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.1))
      (IsTotFun @x0)
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.2))
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.3))
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571))
  :named FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571))
; Equation for FStar.Vector.Base.index
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(44,4-44,9); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Base.index @u0 @x1 @x3 (FStar.UInt32.v @x4)))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Vector.Base.index))
  :named equation_FStar.Vector.Base.index))
; function token typing
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(44,4-44,9); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Vector.Base.index@tok @u0) (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0))
    :pattern ((FStar.Vector.Base.index@tok @u0))
    :qid function_token_typing_FStar.Vector.Base.index))
  :named function_token_typing_FStar.Vector.Base.index))
; kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571))
  :named kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571))
; Name-token correspondence
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(44,4-44,9); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Vector.Base.fst(44,4-44,9); use=FStar.Vector.Base.fst(44,4-44,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Vector.Base.index.1))
    :pattern ((FStar.Vector.Base.index@tok @u0))
    :qid token_correspondence_FStar.Vector.Base.index))
  :named token_correspondence_FStar.Vector.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(44,4-44,9); use=FStar.Vector.Base.fst(44,4-44,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3)))
     (HasType (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Vector.Base.index))
  :named typing_FStar.Vector.Base.index))
(push) ;; push{1
; universe local constant
(declare-fun uu___99 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.index v i ==
;         FStar.Seq.Base.index (FStar.Vector.Base.reveal v) (FStar.UInt32.v i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_index’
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
       (HasType @x0 (Tm_type uu___99))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___99 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___99 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(63,29-63,31)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(221,13-221,54); use=FStar.Vector.Base.fst(63,29-63,31)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(221,13-221,54); use=FStar.Vector.Base.fst(63,29-63,31)
               (=
                (FStar.Vector.Base.index uu___99 @x0 @x1 @x2 @x3)
                (FStar.Seq.Base.index
                 uu___99
                 @x0
                 (FStar.Vector.Base.reveal uu___99 @x0 @x1 @x2)
                 (FStar.UInt32.v @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(63,29-63,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(63,29-63,31)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(63,29-63,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(63,29-63,31)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Vector.Base.reveal_index, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.update (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.update@tok (Universe) Term)
; v: raw a l -> i: index_t v -> x: a -> raw a l
(declare-fun Tm_arrow_0e0403b20470904a263d05a9b057f906 (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Vector.Base.op_String_Assignment; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.update@tok @u0) @x1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_fe902bb23248b1b2edc1f9914bbc6b2c))
  :named @kick_partial_app_fe902bb23248b1b2edc1f9914bbc6b2c))
; interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e0403b20470904a263d05a9b057f906 @u1))
     (and
      ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x5 (FStar.Vector.Base.index_t @u1 @x2 @x3 @x4))
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (FStar.Vector.Base.raw @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906.1))
      (IsTotFun @x0)
      ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906.2))
      ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906.3))
      ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906.4))
      ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x5 (FStar.Vector.Base.index_t @u1 @x2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e0403b20470904a263d05a9b057f906 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906))
  :named FStar.Vector.Base_interpretation_Tm_arrow_0e0403b20470904a263d05a9b057f906))
; Equation for FStar.Vector.Base.update
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(48,4-48,10); use=FStar.Vector.Base.fst(48,4-48,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Seq.Base.upd @u0 @x1 @x3 (FStar.UInt32.v @x4) @x5))
    :pattern ((FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Vector.Base.update))
  :named equation_FStar.Vector.Base.update))
; function token typing
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(48,4-48,10); use=FStar.Vector.Base.fst(48,4-48,10)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Vector.Base.update@tok @u0) (Tm_arrow_0e0403b20470904a263d05a9b057f906 @u0))
    :pattern ((FStar.Vector.Base.update@tok @u0))
    :qid function_token_typing_FStar.Vector.Base.update))
  :named function_token_typing_FStar.Vector.Base.update))
; kinding_Tm_arrow_0e0403b20470904a263d05a9b057f906
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(165,5-170,18); use=FStar.Vector.Base.fsti(169,7-169,8)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0e0403b20470904a263d05a9b057f906 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_0e0403b20470904a263d05a9b057f906 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_0e0403b20470904a263d05a9b057f906))
  :named kinding_Tm_arrow_0e0403b20470904a263d05a9b057f906))
; Name-token correspondence
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(48,4-48,10); use=FStar.Vector.Base.fst(48,4-48,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Vector.Base.fst(48,4-48,10); use=FStar.Vector.Base.fst(48,4-48,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.update@tok @u0) @x1) @x2) @x3) @x4)
        @x5)
       (FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.update@tok @u0) @x1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Vector.Base.update.1))
    :pattern ((FStar.Vector.Base.update@tok @u0))
    :qid token_correspondence_FStar.Vector.Base.update))
  :named token_correspondence_FStar.Vector.Base.update))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.update; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(48,4-48,10); use=FStar.Vector.Base.fst(48,4-48,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3))
      (HasType @x5 @x1))
     (HasType (FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Vector.Base.raw @u0 @x1 @x2)))
    :pattern ((FStar.Vector.Base.update @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Vector.Base.update))
  :named typing_FStar.Vector.Base.update))
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(230,5-232,25); use=FStar.Vector.Base.fsti(230,5-230,10)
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
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v)
;   (x: a)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Seq.Base.seq a).
;     FStar.Vector.Base.reveal (FStar.Vector.Base.update v i x) == any_result ==>
;     (forall (any_result: FStar.Seq.Base.seq a).
;         FStar.Vector.Base.reveal v == any_result ==>
;         FStar.UInt.size (FStar.UInt32.v i) 32 ==>
;         FStar.UInt32.v i >= 0 /\
;         FStar.UInt32.v i < FStar.Seq.Base.length (FStar.Vector.Base.reveal v))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_update’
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
   ;; def=FStar.Vector.Base.fsti(224,0-232,25); use=FStar.Vector.Base.fsti(224,0-232,25)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___120 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___120 @x0 @x1 @x2))
       (HasType @x4 @x0)
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(231,13-231,68)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Seq.Base.seq uu___120 @x0))
          ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Base.fsti(231,13-231,68)
          (=
           (FStar.Vector.Base.reveal
            uu___120
            @x0
            @x1
            (FStar.Vector.Base.update uu___120 @x0 @x1 @x2 @x3 @x4))
           @x6))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(231,13-231,68)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (FStar.Seq.Base.seq uu___120 @x0))
             ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=FStar.Vector.Base.fsti(231,13-231,68)
             (= (FStar.Vector.Base.reveal uu___120 @x0 @x1 @x2) @x7)
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(231,56-231,65)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(231,56-231,65)
              (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32))))
            ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fsti(231,56-231,65)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(231,56-231,65)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(231,56-231,65)
              (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fsti(231,56-231,65)
             (or
              label_2
              ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.Vector.Base.fsti(231,56-231,65)
              (<
               (BoxInt_proj_0 (FStar.UInt32.v @x3))
               (BoxInt_proj_0
                (FStar.Seq.Base.length uu___120 @x0 (FStar.Vector.Base.reveal uu___120 @x0 @x1 @x2)))))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Vector.Base.reveal_update, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.index_t v)
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.reveal (FStar.Vector.Base.update v i x) ==
;         FStar.Seq.Base.upd (FStar.Vector.Base.reveal v) (FStar.UInt32.v i) x ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_update’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___120 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.index_t uu___120 @x0 @x1 @x2))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(64,32-64,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(231,13-231,68); use=FStar.Vector.Base.fst(64,32-64,34)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(231,13-231,68); use=FStar.Vector.Base.fst(64,32-64,34)
               (=
                (FStar.Vector.Base.reveal
                 uu___120
                 @x0
                 @x1
                 (FStar.Vector.Base.update uu___120 @x0 @x1 @x2 @x3 @x4))
                (FStar.Seq.Base.upd
                 uu___120
                 @x0
                 (FStar.Vector.Base.reveal uu___120 @x0 @x1 @x2)
                 (FStar.UInt32.v @x3)
                 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(64,32-64,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(64,32-64,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(64,32-64,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(64,32-64,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Vector.Base.reveal_update, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 (Universe Term Term Term) Term)
; haseq for Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x3 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x5 @x4))
      ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fst(52,4-52,10)
      (Valid
       ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fst(52,4-52,10)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(240,5-242,23); use=FStar.Vector.Base.fsti(240,5-240,10)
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
; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1)
;   (v2: FStar.Vector.Base.raw a l2 {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_append’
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
   ;; def=FStar.Vector.Base.fsti(234,0-242,23); use=FStar.Vector.Base.fsti(234,0-242,23)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___148))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (FStar.Vector.Base.raw uu___148 @x0 @x1))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___148 @x1 @x2 @x0))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(241,25-241,27)
      (or
       label_1
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(241,25-241,27)
       (Valid
        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(241,25-241,27)
        (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)) (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.reveal_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.append (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.append@tok (Universe) Term)
; v1: raw a l1 -> v2: raw a l2 {UInt.size (U32.v l1 + U32.v l2) 32} -> raw a (U32.add l1 l2)
(declare-fun Tm_arrow_fbe4155df057805f8a8305d1a8697a31 (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Vector.Base.op_At_Bar; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_fafb063eeed70824df8b452191fdba86))
  :named @kick_partial_app_fafb063eeed70824df8b452191fdba86))
; interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u1))
     (and
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x5 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x6 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u1 @x3 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (FStar.Vector.Base.raw @u1 @x2 (FStar.UInt32.add @x3 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.1))
      (IsTotFun @x0)
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.2))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.3))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.4))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x5 (FStar.Vector.Base.raw @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
  :named FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
; Equation for FStar.Vector.Base.append
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(52,4-52,10); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Seq.Base.append @u0 @x1 @x4 @x5))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Vector.Base.append))
  :named equation_FStar.Vector.Base.append))
; function token typing
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(52,4-52,10); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Vector.Base.append@tok @u0) (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0))
    :pattern ((FStar.Vector.Base.append@tok @u0))
    :qid function_token_typing_FStar.Vector.Base.append))
  :named function_token_typing_FStar.Vector.Base.append))
; kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
  :named kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
; Name-token correspondence
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(52,4-52,10); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Vector.Base.fst(52,4-52,10); use=FStar.Vector.Base.fst(52,4-52,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
        @x5)
       (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Vector.Base.append.1))
    :pattern ((FStar.Vector.Base.append@tok @u0))
    :qid token_correspondence_FStar.Vector.Base.append))
  :named token_correspondence_FStar.Vector.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(52,4-52,10); use=FStar.Vector.Base.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x4 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x5 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x2 @x3 @x1)))
     (HasType
      (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.add @x2 @x3))))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Vector.Base.append))
  :named typing_FStar.Vector.Base.append))
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1)
;   (v2: FStar.Vector.Base.raw a l2 {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.reveal (FStar.Vector.Base.append v1 v2) ==
;         FStar.Seq.Base.append (FStar.Vector.Base.reveal v1) (FStar.Vector.Base.reveal v2) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_append’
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
       (HasType @x0 (Tm_type uu___148))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (FStar.Vector.Base.raw uu___148 @x0 @x1))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___148 @x1 @x2 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(65,37-65,39)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(241,13-241,70); use=FStar.Vector.Base.fst(65,37-65,39)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(241,13-241,70); use=FStar.Vector.Base.fst(65,37-65,39)
               (=
                (FStar.Vector.Base.reveal
                 uu___148
                 @x0
                 (FStar.UInt32.add @x1 @x2)
                 (FStar.Vector.Base.append uu___148 @x0 @x1 @x2 @x3 @x4))
                (FStar.Seq.Base.append
                 uu___148
                 @x0
                 (FStar.Vector.Base.reveal uu___148 @x0 @x1 @x3)
                 (FStar.Vector.Base.reveal uu___148 @x0 @x2 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(65,37-65,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(65,37-65,39)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(65,37-65,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(65,37-65,39)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Vector.Base.reveal_append, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.sub (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_106e462027263d0b45b481cd5a03bbe6 (Term Term) Term)
; Equation for FStar.Vector.Base.sub
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(56,4-56,7); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Seq.Base.slice @u0 @x1 @x3 (FStar.UInt32.v @x4) (FStar.UInt32.v @x5)))
    :pattern ((FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Vector.Base.sub))
  :named equation_FStar.Vector.Base.sub))
; haseq for Tm_refine_106e462027263d0b45b481cd5a03bbe6
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1))))
    :qid haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fst(56,4-56,7)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fst(56,4-56,7)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(56,4-56,7); use=FStar.Vector.Base.fst(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x5 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x4 @x2)))
     (HasType
      (FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.sub @x5 @x4))))
    :pattern ((FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Vector.Base.sub))
  :named typing_FStar.Vector.Base.sub))
(push) ;; push{1
; universe local constant
(declare-fun uu___159 () Universe)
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
 (! ;; def=FStar.Vector.Base.fsti(250,5-252,24); use=FStar.Vector.Base.fsti(250,5-250,10)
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
(declare-fun Tm_refine_c2d18190a19214e00916902c6f0c6d56 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(251,13-251,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c2d18190a19214e00916902c6f0c6d56))
  :named refinement_kinding_Tm_refine_c2d18190a19214e00916902c6f0c6d56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(251,13-251,75)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(251,13-251,75)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x1)
       (FStar.Vector.Base.raw_length
        @u2
        @x3
        (FStar.UInt32.sub @x4 @x5)
        (FStar.Vector.Base.sub @u2 @x3 @x6 @x7 @x5 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c2d18190a19214e00916902c6f0c6d56))
  :named refinement_interpretation_Tm_refine_c2d18190a19214e00916902c6f0c6d56))
; haseq for Tm_refine_c2d18190a19214e00916902c6f0c6d56
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(251,13-251,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c2d18190a19214e00916902c6f0c6d56 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c2d18190a19214e00916902c6f0c6d56))
  :named haseqTm_refine_c2d18190a19214e00916902c6f0c6d56))

; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.len_t)
;   (j:
;   FStar.Vector.Base.len_t
;     {FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.UInt32.v l})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v j - FStar.UInt32.v i) 32 /\
;   (forall (pure_result: FStar.Vector.Base.len_t).
;       FStar.UInt32.v j - FStar.UInt32.v i = FStar.UInt32.v pure_result ==>
;       FStar.UInt32.sub j i == pure_result ==>
;       (forall (any_result:
;           s:
;           FStar.Seq.Base.seq a
;             {FStar.Seq.Base.length s = FStar.Vector.Base.raw_length (FStar.Vector.Base.sub v i j)}).
;           FStar.Vector.Base.reveal (FStar.Vector.Base.sub v i j) == any_result ==>
;           (forall (return_val:
;               s:
;               FStar.Seq.Base.seq a
;                 { FStar.Seq.Base.length s =
;                   FStar.Vector.Base.raw_length (FStar.Vector.Base.sub v i j) }).
;               return_val == FStar.Vector.Base.reveal (FStar.Vector.Base.sub v i j) ==>
;               FStar.Vector.Base.reveal (FStar.Vector.Base.sub v i j) == return_val ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   FStar.Vector.Base.reveal v == any_result ==>
;                   (FStar.UInt.size (FStar.UInt32.v i) 32 ==> FStar.UInt32.v i >= 0) /\
;                   (forall (return_val: Prims.nat).
;                       return_val == FStar.UInt32.v i ==>
;                       FStar.UInt.size (FStar.UInt32.v j) 32 ==>
;                       FStar.UInt32.v j >= 0 /\
;                       FStar.UInt32.v i <= FStar.UInt32.v j &&
;                       FStar.UInt32.v j <= FStar.Seq.Base.length (FStar.Vector.Base.reveal v))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Vector.Base.reveal_sub’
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
   ;; def=FStar.Vector.Base.fsti(244,0-252,24); use=FStar.Vector.Base.fsti(244,0-252,24)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___159))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___159 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x4 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x3 @x1))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Base.fsti(251,22-251,25)
      (and
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(251,22-251,25)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(251,22-251,25)
        (Valid
         ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(251,22-251,25)
         (FStar.UInt.size
          (Prims.op_Subtraction (FStar.UInt32.v @x4) (FStar.UInt32.v @x3))
          (BoxInt 32))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fsti(251,22-251,25)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (FStar.Vector.Base.len_t Dummy_value))
           ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.Vector.Base.fsti(251,22-251,25)
           (= (Prims.op_Subtraction (FStar.UInt32.v @x4) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x6))
           ;; def=FStar.Vector.Base.fsti(91,6-200,27); use=FStar.Vector.Base.fsti(251,13-251,75)
           (= (FStar.UInt32.sub @x4 @x3) @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(251,13-251,75)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Tm_refine_c2d18190a19214e00916902c6f0c6d56 uu___159 @x0 @x4 @x3 @x1 @x2))
              ;; def=FStar.Vector.Base.fsti(93,10-251,32); use=FStar.Vector.Base.fsti(251,14-251,32)
              (=
               (FStar.Vector.Base.reveal
                uu___159
                @x0
                (FStar.UInt32.sub @x4 @x3)
                (FStar.Vector.Base.sub uu___159 @x0 @x1 @x2 @x3 @x4))
               @x7))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(251,13-251,75)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x8
                  (Tm_refine_c2d18190a19214e00916902c6f0c6d56 uu___159 @x0 @x4 @x3 @x1 @x2))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(251,13-251,75)
                 (=
                  @x8
                  (FStar.Vector.Base.reveal
                   uu___159
                   @x0
                   (FStar.UInt32.sub @x4 @x3)
                   (FStar.Vector.Base.sub uu___159 @x0 @x1 @x2 @x3 @x4)))
                 ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Base.fsti(251,13-251,75)
                 (=
                  (FStar.Vector.Base.reveal
                   uu___159
                   @x0
                   (FStar.UInt32.sub @x4 @x3)
                   (FStar.Vector.Base.sub uu___159 @x0 @x1 @x2 @x3 @x4))
                  @x8))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Base.fsti(251,13-251,75)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 (FStar.Seq.Base.seq uu___159 @x0))
                    ;; def=FStar.Seq.Base.fsti(64,23-64,24); use=FStar.Vector.Base.fsti(251,13-251,75)
                    (= (FStar.Vector.Base.reveal uu___159 @x0 @x1 @x2) @x9))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Base.fsti(251,13-251,75)
                   (and
                    (implies
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(251,55-251,64)
                     (Valid
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(251,55-251,64)
                      (FStar.UInt.size (FStar.UInt32.v @x3) (BoxInt 32)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(251,55-251,64)
                     (or
                      label_2
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(251,55-251,64)
                      (>= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Base.fsti(251,13-251,75)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.nat)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Base.fsti(251,13-251,75)
                        (= @x10 (FStar.UInt32.v @x3))
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(251,65-251,74)
                        (Valid
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(251,65-251,74)
                         (FStar.UInt.size (FStar.UInt32.v @x4) (BoxInt 32))))
                       ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Vector.Base.fsti(251,65-251,74)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(251,65-251,74)
                        (or
                         label_3
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(251,65-251,74)
                         (>= (BoxInt_proj_0 (FStar.UInt32.v @x4)) (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=FStar.Vector.Base.fsti(251,65-251,74); use=FStar.Vector.Base.fsti(251,65-251,74)
                        (or
                         label_4
                         (BoxBool_proj_0
                          (Prims.op_LessThanOrEqual (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))))
                        ;; def=FStar.Vector.Base.fsti(251,65-251,74); use=FStar.Vector.Base.fsti(251,65-251,74)
                        (or
                         label_5
                         (BoxBool_proj_0
                          (Prims.op_LessThanOrEqual
                           (FStar.UInt32.v @x4)
                           (FStar.Seq.Base.length
                            uu___159
                            @x0
                            (FStar.Vector.Base.reveal uu___159 @x0 @x1 @x2)))))))
                      :qid @query.5))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Vector.Base.reveal_sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___159 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (i: FStar.Vector.Base.len_t)
;   (j:
;   FStar.Vector.Base.len_t
;     {FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.UInt32.v l}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.reveal (FStar.Vector.Base.sub v i j) ==
;         FStar.Seq.Base.slice (FStar.Vector.Base.reveal v) (FStar.UInt32.v i) (FStar.UInt32.v j) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_sub’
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
       (HasType @x0 (Tm_type uu___159))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___159 @x0 @x1))
       (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x4 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x3 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(66,29-66,31)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(251,13-251,75); use=FStar.Vector.Base.fst(66,29-66,31)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(251,13-251,75); use=FStar.Vector.Base.fst(66,29-66,31)
               (=
                (FStar.Vector.Base.reveal
                 uu___159
                 @x0
                 (FStar.UInt32.sub @x4 @x3)
                 (FStar.Vector.Base.sub uu___159 @x0 @x1 @x2 @x3 @x4))
                (FStar.Seq.Base.slice
                 uu___159
                 @x0
                 (FStar.Vector.Base.reveal uu___159 @x0 @x1 @x2)
                 (FStar.UInt32.v @x3)
                 (FStar.UInt32.v @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(66,29-66,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(66,29-66,31)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(66,29-66,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(66,29-66,31)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Vector.Base.reveal_sub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.t (Universe Term) Term)
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun Tm_abs_664e6cecde4a1346f36a6281806421b5 (Universe Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; l: len_t -> Prims.GTot Type
(declare-fun Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 (Universe) Term)
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
; interpretation_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,13-72,18); use=FStar.Vector.Base.fst(72,10-72,29)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 @u1))
     (and
      ;; def=FStar.Vector.Base.fst(72,13-72,18); use=FStar.Vector.Base.fst(72,10-72,29)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
         (HasType (ApplyTT @x0 @x2) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166))
  :named FStar.Vector.Base_interpretation_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; Equation for FStar.Vector.Base.t
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,4-72,5); use=FStar.Vector.Base.fst(72,4-72,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Vector.Base.t @u0 @x1)
     (Prims.dtuple2
      U_zero
      @u0
      (FStar.Vector.Base.len_t Dummy_value)
      (Tm_abs_664e6cecde4a1346f36a6281806421b5 @u0 @x1)))
    :pattern ((FStar.Vector.Base.t @u0 @x1))
    :qid equation_FStar.Vector.Base.t))
  :named equation_FStar.Vector.Base.t))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; interpretation_Tm_abs_664e6cecde4a1346f36a6281806421b5
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,21-72,28); use=FStar.Vector.Base.fst(72,21-72,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_664e6cecde4a1346f36a6281806421b5 @u1 @x2) @x0)
     (FStar.Vector.Base.raw @u1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_664e6cecde4a1346f36a6281806421b5 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_664e6cecde4a1346f36a6281806421b5))
  :named interpretation_Tm_abs_664e6cecde4a1346f36a6281806421b5))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,13-72,18); use=FStar.Vector.Base.fst(72,10-72,29)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166))
  :named kinding_Tm_arrow_6faa8e95c19c640454632f3e4b6a7166))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,4-72,5); use=FStar.Vector.Base.fst(72,4-72,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Vector.Base.t @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Vector.Base.t @u0 @x1))
    :qid typing_FStar.Vector.Base.t))
  :named typing_FStar.Vector.Base.t))
; typing_Tm_abs_664e6cecde4a1346f36a6281806421b5
;;; Fact-ids: Name FStar.Vector.Base.t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(72,21-72,28); use=FStar.Vector.Base.fst(72,21-72,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_664e6cecde4a1346f36a6281806421b5 @u0 @x1)
     (Tm_arrow_6faa8e95c19c640454632f3e4b6a7166 @u0))
    :pattern ((Tm_abs_664e6cecde4a1346f36a6281806421b5 @u0 @x1))
    :qid typing_Tm_abs_664e6cecde4a1346f36a6281806421b5))
  :named typing_Tm_abs_664e6cecde4a1346f36a6281806421b5))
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Prims.hasEq a /\
;     (forall (pure_result: Prims.unit). Prims.hasEq (FStar.Vector.Base.t a) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let t_has_eq’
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
      (HasType @x0 (Tm_type a))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Vector.Base.fsti(265,14-265,23); use=FStar.Vector.Base.fst(76,17-76,19)
          (Valid
           ;; def=FStar.Vector.Base.fsti(265,14-265,23); use=FStar.Vector.Base.fst(76,17-76,19)
           (Prims.hasEq a @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(76,17-76,19)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(266,14-266,27); use=FStar.Vector.Base.fst(76,17-76,19)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(266,14-266,27); use=FStar.Vector.Base.fst(76,17-76,19)
               (Valid
                ;; def=FStar.Vector.Base.fsti(266,14-266,27); use=FStar.Vector.Base.fst(76,17-76,19)
                (Prims.hasEq a (FStar.Vector.Base.t a @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(76,17-76,19)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(76,17-76,19)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(76,17-76,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(76,17-76,19)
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

; QUERY ID: (FStar.Vector.Base.t_has_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.len (Universe Term Term) Term)
; Equation for FStar.Vector.Base.len
;;; Fact-ids: Name FStar.Vector.Base.len; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(79,4-79,7); use=FStar.Vector.Base.fst(79,4-79,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Vector.Base.len @u0 @x1 @x2) (let ((@lb3 @x2)) (Prims.Mkdtuple2_@_1 @lb3)))
    :pattern ((FStar.Vector.Base.len @u0 @x1 @x2))
    :qid equation_FStar.Vector.Base.len))
  :named equation_FStar.Vector.Base.len))
; Lemma: FStar.Vector.Base.t_has_eq
;;; Fact-ids: Name FStar.Vector.Base.t_has_eq; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Vector.Base.fsti(265,14-265,23); use=FStar.Vector.Base.fst(76,4-76,12)
      (Valid
       ;; def=FStar.Vector.Base.fsti(265,14-265,23); use=FStar.Vector.Base.fst(76,4-76,12)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Vector.Base.fsti(266,14-266,27); use=FStar.Vector.Base.fst(76,4-76,12)
     (Valid
      ;; def=FStar.Vector.Base.fsti(266,14-266,27); use=FStar.Vector.Base.fst(76,4-76,12)
      (Prims.hasEq @u0 (FStar.Vector.Base.t @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Vector.Base.t @u0 @x1)))
    :qid lemma_FStar.Vector.Base.t_has_eq))
  :named lemma_FStar.Vector.Base.t_has_eq))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.len; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(79,4-79,7); use=FStar.Vector.Base.fst(79,4-79,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Vector.Base.t @u0 @x1)))
     (HasType (FStar.Vector.Base.len @u0 @x1 @x2) (FStar.Vector.Base.len_t Dummy_value)))
    :pattern ((FStar.Vector.Base.len @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.len))
  :named typing_FStar.Vector.Base.len))
(push) ;; push{1
; universe local constant
(declare-fun uu___21 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: FStar.Vector.Base.t a).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v (FStar.Vector.Base.len x)) 32 ==>
;   FStar.UInt32.v (FStar.Vector.Base.len x) >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let length’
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
      (and
       (HasType @x0 (Tm_type uu___21))
       (HasType @x1 (FStar.Vector.Base.t uu___21 @x0))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(277,37-277,50)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Vector.Base.fsti(277,37-277,50)
        (FStar.UInt.size (FStar.UInt32.v (FStar.Vector.Base.len uu___21 @x0 @x1)) (BoxInt 32))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(277,37-277,50)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Vector.Base.fsti(277,37-277,50)
       (>=
        (BoxInt_proj_0 (FStar.UInt32.v (FStar.Vector.Base.len uu___21 @x0 @x1)))
        (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Vector.Base.length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___18 () Universe)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type) (_: FStar.Vector.Base.t a).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.Vector.Base.len_t) (b: FStar.Vector.Base.raw a b).
;     _ == (| b, b |) ==>
;     FStar.Seq.Base.length b = FStar.UInt32.v b ==>
;     FStar.Seq.Base.length b = FStar.UInt32.v (FStar.Vector.Base.len _)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_raw’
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
      (and (HasType @x0 (Tm_type uu___18)) (HasType @x1 (FStar.Vector.Base.t uu___18 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Vector.Base.fst(82,25-82,26)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Vector.Base.fst(82,25-82,26)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.Vector.Base.raw uu___18 @x0 @x2))
             ;; def=FStar.Vector.Base.fst(82,14-82,22); use=FStar.Vector.Base.fst(82,25-82,26)
             (=
              @x1
              (Prims.Mkdtuple2
               U_zero
               uu___18
               (FStar.Vector.Base.len_t Dummy_value)
               (Tm_abs_664e6cecde4a1346f36a6281806421b5 uu___18 @x0)
               @x2
               @x3))
             ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(82,25-82,26)
             (= (FStar.Seq.Base.length uu___18 @x0 @x3) (FStar.UInt32.v @x2)))
            ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(82,25-82,26)
            (or
             label_1
             ;; def=FStar.Vector.Base.fst(21,24-21,44); use=FStar.Vector.Base.fst(82,25-82,26)
             (=
              (FStar.Seq.Base.length uu___18 @x0 @x3)
              (FStar.UInt32.v (FStar.Vector.Base.len uu___18 @x0 @x1)))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Vector.Base.as_raw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *) FStar.Vector.Base.len (| l, v |) = l
; Context: While encoding a query
; While typechecking the top-level declaration ‘let from_raw’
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
       (HasType @x0 (Tm_type uu___33))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___33 @x0 @x1)))
      ;; def=FStar.Vector.Base.fsti(290,11-290,20); use=FStar.Vector.Base.fst(85,23-85,33)
      (or
       label_1
       ;; def=FStar.Vector.Base.fsti(290,11-290,20); use=FStar.Vector.Base.fst(85,23-85,33)
       (=
        (FStar.Vector.Base.len
         uu___33
         @x0
         (Prims.Mkdtuple2
          U_zero
          uu___33
          (FStar.Vector.Base.len_t Dummy_value)
          (Tm_abs_664e6cecde4a1346f36a6281806421b5 uu___33 @x0)
          @x1
          @x2))
        @x1)))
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

; QUERY ID: (FStar.Vector.Base.from_raw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.as_raw (Universe Term Term) Term)
(declare-fun FStar.Vector.Base.from_raw (Universe Term Term Term) Term)
(declare-fun Tm_refine_998d37ef460e530f45e8fed7e313bf0a (Universe Term Term) Term)
; Equation for FStar.Vector.Base.as_raw
;;; Fact-ids: Name FStar.Vector.Base.as_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(82,4-82,10); use=FStar.Vector.Base.fst(82,4-82,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Vector.Base.as_raw @u0 @x1 @x2) (let ((@lb3 @x2)) (Prims.Mkdtuple2_@_2 @lb3)))
    :pattern ((FStar.Vector.Base.as_raw @u0 @x1 @x2))
    :qid equation_FStar.Vector.Base.as_raw))
  :named equation_FStar.Vector.Base.as_raw))
; Equation for FStar.Vector.Base.from_raw
;;; Fact-ids: Name FStar.Vector.Base.from_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(85,4-85,12); use=FStar.Vector.Base.fst(85,4-85,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3)
     (Prims.Mkdtuple2
      U_zero
      @u0
      (FStar.Vector.Base.len_t Dummy_value)
      (Tm_abs_664e6cecde4a1346f36a6281806421b5 @u0 @x1)
      @x2
      @x3))
    :pattern ((FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.from_raw))
  :named equation_FStar.Vector.Base.from_raw))
; haseq for Tm_refine_998d37ef460e530f45e8fed7e313bf0a
;;; Fact-ids: Name FStar.Vector.Base.from_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(290,5-290,21); use=FStar.Vector.Base.fst(85,4-85,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.t @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u0 @x1 @x2))))
    :qid haseqTm_refine_998d37ef460e530f45e8fed7e313bf0a))
  :named haseqTm_refine_998d37ef460e530f45e8fed7e313bf0a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.from_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(290,5-290,21); use=FStar.Vector.Base.fst(85,4-85,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.t @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(290,11-290,20); use=FStar.Vector.Base.fst(85,4-85,12)
      (= (FStar.Vector.Base.len @u2 @x3 @x1) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_998d37ef460e530f45e8fed7e313bf0a))
  :named refinement_interpretation_Tm_refine_998d37ef460e530f45e8fed7e313bf0a))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.from_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(290,5-290,21); use=FStar.Vector.Base.fst(85,4-85,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_998d37ef460e530f45e8fed7e313bf0a))
  :named refinement_kinding_Tm_refine_998d37ef460e530f45e8fed7e313bf0a))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.as_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(82,4-82,10); use=FStar.Vector.Base.fst(82,4-82,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Vector.Base.t @u0 @x1)))
     (HasType
      (FStar.Vector.Base.as_raw @u0 @x1 @x2)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.Vector.Base.len @u0 @x1 @x2))))
    :pattern ((FStar.Vector.Base.as_raw @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.as_raw))
  :named typing_FStar.Vector.Base.as_raw))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.from_raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fst(85,4-85,12); use=FStar.Vector.Base.fst(85,4-85,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType
      (FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3)
      (Tm_refine_998d37ef460e530f45e8fed7e313bf0a @u0 @x1 @x2)))
    :pattern ((FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.from_raw))
  :named typing_FStar.Vector.Base.from_raw))
(push) ;; push{1
; universe local constant
(declare-fun uu___76 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: FStar.Vector.Base.len_t) (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.as_raw (FStar.Vector.Base.from_raw v) == v ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_raw_from_raw’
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
       (HasType @x0 (Tm_type uu___76))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___76 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(88,30-88,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(297,20-297,46); use=FStar.Vector.Base.fst(88,30-88,32)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(297,20-297,46); use=FStar.Vector.Base.fst(88,30-88,32)
               (=
                (FStar.Vector.Base.as_raw
                 uu___76
                 @x0
                 (FStar.Vector.Base.from_raw uu___76 @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(88,30-88,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(88,30-88,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(88,30-88,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(88,30-88,32)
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

; QUERY ID: (FStar.Vector.Base.as_raw_from_raw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Vector.Base.as_raw_from_raw
;;; Fact-ids: Name FStar.Vector.Base.as_raw_from_raw; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     ;; def=FStar.Vector.Base.fsti(297,20-297,46); use=FStar.Vector.Base.fst(88,4-88,19)
     (= (FStar.Vector.Base.as_raw @u0 @x1 (FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3)) @x3))
    :pattern ((FStar.Vector.Base.from_raw @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Vector.Base.as_raw_from_raw))
  :named lemma_FStar.Vector.Base.as_raw_from_raw))
(push) ;; push{1
; universe local constant
(declare-fun uu___65 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: FStar.Vector.Base.t a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Vector.Base.from_raw (FStar.Vector.Base.as_raw x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let from_raw_as_raw’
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
      (and (HasType @x0 (Tm_type uu___65)) (HasType @x1 (FStar.Vector.Base.t uu___65 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fst(89,27-89,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Vector.Base.fsti(303,20-303,46); use=FStar.Vector.Base.fst(89,27-89,29)
              (or
               label_2
               ;; def=FStar.Vector.Base.fsti(303,20-303,46); use=FStar.Vector.Base.fst(89,27-89,29)
               (=
                (FStar.Vector.Base.from_raw
                 uu___65
                 @x0
                 (FStar.Vector.Base.len uu___65 @x0 @x1)
                 (FStar.Vector.Base.as_raw uu___65 @x0 @x1))
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(89,27-89,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(89,27-89,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(89,27-89,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Base.fst(89,27-89,29)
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

; QUERY ID: (FStar.Vector.Base.from_raw_as_raw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.length (Universe Term Term) Term)
; Equation for FStar.Vector.Base.length
;;; Fact-ids: Name FStar.Vector.Base.length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(277,4-277,10); use=FStar.Vector.Base.fsti(277,4-277,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Vector.Base.length @u0 @x1 @x2) (FStar.UInt32.v (FStar.Vector.Base.len @u0 @x1 @x2)))
    :pattern ((FStar.Vector.Base.length @u0 @x1 @x2))
    :qid equation_FStar.Vector.Base.length))
  :named equation_FStar.Vector.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(277,4-277,10); use=FStar.Vector.Base.fsti(277,4-277,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Vector.Base.t @u0 @x1)))
     (HasType (FStar.Vector.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Vector.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.length))
  :named typing_FStar.Vector.Base.length))
(push) ;; push{1
; universe local constant
(declare-fun uu___92 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(330,4-330,53); use=FStar.Vector.Base.fsti(330,4-330,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6f24724124012b085e1bfb27a1ce5f0))
  :named refinement_kinding_Tm_refine_b6f24724124012b085e1bfb27a1ce5f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(330,4-330,53); use=FStar.Vector.Base.fsti(330,4-330,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.t @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(330,12-330,51); use=FStar.Vector.Base.fsti(330,12-330,51)
      (Valid
       ;; def=FStar.Vector.Base.fsti(330,12-330,51); use=FStar.Vector.Base.fsti(330,12-330,51)
       (FStar.UInt.size
        (Prims.op_Addition
         (FStar.Vector.Base.length @u2 @x3 @x4)
         (FStar.Vector.Base.length @u2 @x3 @x1))
        (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b6f24724124012b085e1bfb27a1ce5f0))
  :named refinement_interpretation_Tm_refine_b6f24724124012b085e1bfb27a1ce5f0))
; haseq for Tm_refine_b6f24724124012b085e1bfb27a1ce5f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(330,4-330,53); use=FStar.Vector.Base.fsti(330,4-330,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.t @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 @u0 @x1 @x2))))
    :qid haseqTm_refine_b6f24724124012b085e1bfb27a1ce5f0))
  :named haseqTm_refine_b6f24724124012b085e1bfb27a1ce5f0))
; Encoding query formula : forall (a: Type)
;   (x1: FStar.Vector.Base.t a)
;   (x2:
;   FStar.Vector.Base.t a
;     {FStar.UInt.size (FStar.Vector.Base.length x1 + FStar.Vector.Base.length x2) 32}).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v (FStar.Vector.Base.len x1) +
;       FStar.UInt32.v (FStar.Vector.Base.len x2))
;     32 /\
;   (forall (pure_result: FStar.Vector.Base.len_t).
;       FStar.UInt32.v (FStar.Vector.Base.len x1) + FStar.UInt32.v (FStar.Vector.Base.len x2) =
;       FStar.UInt32.v pure_result ==>
;       FStar.UInt32.add (FStar.Vector.Base.len x1) (FStar.Vector.Base.len x2) == pure_result ==>
;       FStar.UInt.size (FStar.UInt32.v (FStar.Vector.Base.len x1) +
;           FStar.UInt32.v (FStar.Vector.Base.len x2))
;         32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_At_At’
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
       (HasType @x0 (Tm_type uu___92))
       (HasType @x1 (FStar.Vector.Base.t uu___92 @x0))
       (HasType @x2 (Tm_refine_b6f24724124012b085e1bfb27a1ce5f0 uu___92 @x0 @x1)))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Base.fsti(332,24-332,26)
      (and
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(332,24-332,26)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(332,24-332,26)
        (Valid
         ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Base.fsti(332,24-332,26)
         (FStar.UInt.size
          (Prims.op_Addition
           (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x1))
           (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x2)))
          (BoxInt 32))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fsti(332,24-332,26)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
           ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Base.fsti(332,24-332,26)
           (=
            (Prims.op_Addition
             (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x1))
             (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x2)))
            (FStar.UInt32.v @x3))
           ;; def=FStar.Vector.Base.fsti(185,21-288,7); use=FStar.Vector.Base.fsti(332,4-332,37)
           (=
            (FStar.UInt32.add
             (FStar.Vector.Base.len uu___92 @x0 @x1)
             (FStar.Vector.Base.len uu___92 @x0 @x2))
            @x3))
          ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(332,27-332,36)
          (or
           label_2
           ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(332,27-332,36)
           (Valid
            ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(332,27-332,36)
            (FStar.UInt.size
             (Prims.op_Addition
              (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x1))
              (FStar.UInt32.v (FStar.Vector.Base.len uu___92 @x0 @x2)))
             (BoxInt 32)))))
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

; QUERY ID: (FStar.Vector.Base.op_At_At, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___93 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(341,4-341,50); use=FStar.Vector.Base.fsti(341,4-341,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
  :named refinement_kinding_Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(341,4-341,50); use=FStar.Vector.Base.fsti(341,4-341,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(341,18-341,28); use=FStar.Vector.Base.fsti(341,18-341,28)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(341,32-341,47); use=FStar.Vector.Base.fsti(341,32-341,47)
      (<=
       (BoxInt_proj_0 (FStar.UInt32.v @x1))
       (BoxInt_proj_0 (FStar.Vector.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
  :named refinement_interpretation_Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
; haseq for Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Base.fsti(341,4-341,50); use=FStar.Vector.Base.fsti(341,4-341,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
  :named haseqTm_refine_fd3d370c25ec8565b2dc53a12efd82e3))
; Encoding query formula : forall (a: Type)
;   (x: FStar.Vector.Base.t a)
;   (i: FStar.Vector.Base.len_t)
;   (j:
;   FStar.Vector.Base.len_t
;     {FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.Vector.Base.length x}).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v j - FStar.UInt32.v i) 32 /\
;   (forall (pure_result: FStar.Vector.Base.len_t).
;       FStar.UInt32.v j - FStar.UInt32.v i = FStar.UInt32.v pure_result ==>
;       FStar.UInt32.sub j i == pure_result ==>
;       FStar.UInt32.v i <= FStar.UInt32.v j /\ FStar.UInt32.v j <= FStar.Vector.Base.length x ==>
;       FStar.UInt32.v i <= FStar.UInt32.v j /\
;       FStar.UInt32.v j <= FStar.UInt32.v (FStar.Vector.Base.len x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slice’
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
       (HasType @x0 (Tm_type uu___93))
       (HasType @x1 (FStar.Vector.Base.t uu___93 @x0))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (Tm_refine_fd3d370c25ec8565b2dc53a12efd82e3 uu___93 @x2 @x0 @x1)))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Base.fsti(343,14-343,17)
      (and
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(343,14-343,17)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(343,14-343,17)
        (Valid
         ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Base.fsti(343,14-343,17)
         (FStar.UInt.size
          (Prims.op_Subtraction (FStar.UInt32.v @x3) (FStar.UInt32.v @x2))
          (BoxInt 32))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Base.fsti(343,14-343,17)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
           ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.Vector.Base.fsti(343,14-343,17)
           (= (Prims.op_Subtraction (FStar.UInt32.v @x3) (FStar.UInt32.v @x2)) (FStar.UInt32.v @x4))
           ;; def=FStar.Vector.Base.fsti(200,21-288,7); use=FStar.Vector.Base.fsti(343,4-343,33)
           (= (FStar.UInt32.sub @x3 @x2) @x4)
           ;; def=FStar.Vector.Base.fsti(341,18-341,28); use=FStar.Vector.Base.fsti(343,31-343,32)
           (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x3)))
           ;; def=FStar.Vector.Base.fsti(341,32-341,47); use=FStar.Vector.Base.fsti(343,31-343,32)
           (<=
            (BoxInt_proj_0 (FStar.UInt32.v @x3))
            (BoxInt_proj_0 (FStar.Vector.Base.length uu___93 @x0 @x1))))
          ;; def=FStar.Vector.Base.fsti(199,18-199,42); use=FStar.Vector.Base.fsti(343,31-343,32)
          (and
           ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fsti(343,31-343,32)
           (or
            label_2
            ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fsti(343,31-343,32)
            (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x3))))
           ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fsti(343,31-343,32)
           (or
            label_3
            ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fsti(343,31-343,32)
            (<=
             (BoxInt_proj_0 (FStar.UInt32.v @x3))
             (BoxInt_proj_0 (FStar.UInt32.v (FStar.Vector.Base.len uu___93 @x0 @x1)))))))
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

; QUERY ID: (FStar.Vector.Base.slice, 1)
; STATUS: unsat
