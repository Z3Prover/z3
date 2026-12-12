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

(declare-fun FStar.Bytes.bytes (Dummy_sort) Term)
(declare-fun FStar.Bytes.len (Term) Term)
(declare-fun FStar.Bytes.reveal (Term) Term)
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
(declare-fun FStar.UInt8.t (Dummy_sort) Term)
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
(declare-fun Prims.unit () Term)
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
;;; Fact-ids: Name FStar.Bytes.bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(46,4-46,9); use=FStar.Bytes.fsti(46,4-46,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Bytes.bytes @u0) Tm_refine_9d6af3f3535473623f7aec2f0501897f)
    :pattern ((FStar.Bytes.bytes @u0))
    :qid typing_FStar.Bytes.bytes))
  :named typing_FStar.Bytes.bytes))
; free var typing
;;; Fact-ids: Name FStar.Bytes.len; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(47,4-47,7); use=FStar.Bytes.fsti(47,4-47,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Bytes.bytes Dummy_value))
     (HasType (FStar.Bytes.len @x0) (FStar.UInt32.t Dummy_value)))
    :pattern ((FStar.Bytes.len @x0))
    :qid typing_FStar.Bytes.len))
  :named typing_FStar.Bytes.len))
; free var typing
;;; Fact-ids: Name FStar.Bytes.reveal; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(52,4-52,10); use=FStar.Bytes.fsti(52,4-52,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Bytes.bytes Dummy_value))
     (HasType (FStar.Bytes.reveal @x0) (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((FStar.Bytes.reveal @x0))
    :qid typing_FStar.Bytes.reveal))
  :named typing_FStar.Bytes.reveal))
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
;;; Fact-ids: Name FStar.UInt8.t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(47,8-47,9); use=FStar.UInt8.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt8.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt8.t @u0))
    :qid typing_FStar.UInt8.t))
  :named typing_FStar.UInt8.t))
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
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(58,5-60,39); use=FStar.Bytes.fsti(58,5-58,10)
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
(declare-fun Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,20-58,52)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,20-58,52)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(58,20-58,52)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,20-58,52)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,20-58,52)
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
; Encoding query formula : forall (x: FStar.Bytes.bytes) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.nat).
;     FStar.Seq.Base.length (FStar.Bytes.reveal x) == any_result ==>
;     (FStar.Seq.Base.length (FStar.Bytes.reveal x) >= 0 ==>
;       FStar.Seq.Base.length (FStar.Bytes.reveal x) >= 0 \/
;       FStar.UInt.size (FStar.Seq.Base.length (FStar.Bytes.reveal x)) 32) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;         return_val == FStar.Seq.Base.length (FStar.Bytes.reveal x) ==>
;         FStar.Seq.Base.length (FStar.Bytes.reveal x) == return_val ==>
;         FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len x)) 32 ==>
;         FStar.UInt32.v (FStar.Bytes.len x) >= 0 \/
;         FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len x)) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.length_reveal’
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
   ;; def=FStar.Bytes.fsti(56,0-60,39); use=FStar.Bytes.fsti(56,0-60,39)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(58,20-58,52)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,20-58,52)
          (= (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(58,20-58,52)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(58,21-58,40)
           (>=
            (BoxInt_proj_0
             (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,21-58,40)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(58,21-58,40)
            (>=
             (BoxInt_proj_0
              (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,21-58,40)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,21-58,40)
             (FStar.UInt.size
              (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0))
              (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(58,20-58,52)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(58,20-58,52)
              (=
               @x3
               (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))
              ;; def=FStar.Bytes.fsti(58,20-58,52); use=FStar.Bytes.fsti(58,20-58,52)
              (=
               (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0))
               @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,43-58,51)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,43-58,51)
               (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,43-58,51)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(58,43-58,51)
              (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,43-58,51)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(58,43-58,51)
               (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32)))))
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

; QUERY ID: (FStar.Bytes.length_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Bytes.length_reveal
;;; Fact-ids: Name FStar.Bytes.length_reveal; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Bytes.bytes Dummy_value))
     ;; def=FStar.Bytes.fsti(58,20-58,52); use=FStar.Bytes.fsti(58,20-58,52)
     (=
      (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0))
      (FStar.UInt32.v (FStar.Bytes.len @x0))))
    :pattern ((FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))
    :pattern ((FStar.Bytes.len @x0))
    :qid lemma_FStar.Bytes.length_reveal))
  :named lemma_FStar.Bytes.length_reveal))
(push) ;; push{1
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
 (! ;; def=FStar.Bytes.fsti(68,5-69,29); use=FStar.Bytes.fsti(68,5-68,10)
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
; Encoding query formula : forall (x: FStar.Bytes.bytes) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;     FStar.Bytes.reveal x == any_result ==>
;     FStar.Seq.Base.length (FStar.Bytes.reveal x) < Prims.pow2 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.hide_reveal’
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
   ;; def=FStar.Bytes.fsti(66,0-69,29); use=FStar.Bytes.fsti(66,0-69,29)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(68,20-68,41)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
          ;; def=FStar.Bytes.fsti(63,4-68,36); use=FStar.Bytes.fsti(68,21-68,36)
          (= (FStar.Bytes.reveal @x0) @x2))
         ;; def=FStar.Bytes.fsti(63,17-63,37); use=FStar.Bytes.fsti(68,26-68,36)
         (or
          label_1
          ;; def=FStar.Bytes.fsti(63,17-63,37); use=FStar.Bytes.fsti(68,26-68,36)
          (<
           (BoxInt_proj_0
            (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))
           (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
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

; QUERY ID: (FStar.Bytes.hide_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.hide (Term) Term)
(declare-fun Tm_refine_097d5b85a1072a404d410de269bd95b3 () Term)
(declare-fun Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b () Term)
; haseq for Tm_refine_097d5b85a1072a404d410de269bd95b3
;;; Fact-ids: Name FStar.Bytes.hide; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_097d5b85a1072a404d410de269bd95b3))
   (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))))
  :named haseqTm_refine_097d5b85a1072a404d410de269bd95b3))
; haseq for Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b
;;; Fact-ids: Name FStar.Bytes.reveal_hide; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
   (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))))
  :named haseqTm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
; Lemma: FStar.Bytes.hide_reveal
;;; Fact-ids: Name FStar.Bytes.hide_reveal; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Bytes.bytes Dummy_value))
     ;; def=FStar.Bytes.fsti(68,20-68,41); use=FStar.Bytes.fsti(68,20-68,41)
     (= (FStar.Bytes.hide (FStar.Bytes.reveal @x0)) @x0))
    :pattern ((FStar.Bytes.reveal @x0))
    :qid lemma_FStar.Bytes.hide_reveal))
  :named lemma_FStar.Bytes.hide_reveal))
; Lemma: FStar.Bytes.reveal_hide
;;; Fact-ids: Name FStar.Bytes.reveal_hide; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b)
     ;; def=FStar.Bytes.fsti(73,20-73,42); use=FStar.Bytes.fsti(73,20-73,42)
     (= (FStar.Bytes.reveal (FStar.Bytes.hide @x0)) @x0))
    :pattern ((FStar.Bytes.hide @x0))
    :qid lemma_FStar.Bytes.reveal_hide))
  :named lemma_FStar.Bytes.reveal_hide))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.hide; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(63,4-63,38); use=FStar.Bytes.fsti(63,4-63,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_097d5b85a1072a404d410de269bd95b3)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
      ;; def=FStar.Bytes.fsti(63,17-63,37); use=FStar.Bytes.fsti(63,17-63,37)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_097d5b85a1072a404d410de269bd95b3))
    :qid refinement_interpretation_Tm_refine_097d5b85a1072a404d410de269bd95b3))
  :named refinement_interpretation_Tm_refine_097d5b85a1072a404d410de269bd95b3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.reveal_hide; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(72,4-72,38); use=FStar.Bytes.fsti(72,4-72,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
      ;; def=FStar.Bytes.fsti(72,17-72,37); use=FStar.Bytes.fsti(72,17-72,37)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
    :qid refinement_interpretation_Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
  :named refinement_interpretation_Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.hide; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_097d5b85a1072a404d410de269bd95b3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_097d5b85a1072a404d410de269bd95b3))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.reveal_hide; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_59c8d3449ef6ba1a7248b095ad80a36b))
; free var typing
;;; Fact-ids: Name FStar.Bytes.hide; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(62,4-62,8); use=FStar.Bytes.fsti(62,4-62,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_097d5b85a1072a404d410de269bd95b3)
     (HasType (FStar.Bytes.hide @x0) (FStar.Bytes.bytes Dummy_value)))
    :pattern ((FStar.Bytes.hide @x0))
    :qid typing_FStar.Bytes.hide))
  :named typing_FStar.Bytes.hide))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_924bb3e83dc57a3f506ccaedb3e29376 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_924bb3e83dc57a3f506ccaedb3e29376 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,22-76,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,22-76,43)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,22-76,43)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,22-76,43)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,22-76,43)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
    :qid refinement_interpretation_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
  :named refinement_interpretation_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
; haseq for Tm_refine_924bb3e83dc57a3f506ccaedb3e29376
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_924bb3e83dc57a3f506ccaedb3e29376))
; Encoding query formula : forall (l: Prims.nat) (b: FStar.Bytes.bytes).
;   (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;     FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 \/
;     FStar.UInt32.v (FStar.Bytes.len b) >= 0) /\
;   (forall (return_val: x: Prims.int{FStar.UInt.size x 32 \/ x >= 0}).
;       return_val == FStar.UInt32.v (FStar.Bytes.len b) ==> l >= 0 ==> FStar.UInt.size l 32 \/ l >= 0
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lbytes’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.Bytes.bytes Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(76,22-76,43)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,30-76,38)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,30-76,38)
         (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x1)) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,30-76,38)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,30-76,38)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,30-76,38)
          (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x1)) (BoxInt 32)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,30-76,38)
         (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(76,22-76,43)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(76,22-76,43)
           (= @x2 (FStar.UInt32.v (FStar.Bytes.len @x1)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,41-76,42)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,41-76,42)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,41-76,42)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(76,41-76,42)
            (FStar.UInt.size @x0 (BoxInt 32)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,41-76,42)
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

; QUERY ID: (FStar.Bytes.lbytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.empty_bytes (Dummy_sort) Term)
(declare-fun FStar.Bytes.lbytes (Term) Term)
(declare-fun Tm_refine_71ea40360194fe02ee1272538c9cacbc (Term) Term)
; Equation for FStar.Bytes.lbytes
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(76,5-76,11); use=FStar.Bytes.fsti(76,5-76,11)
  (forall ((@x0 Term))
   (! (= (FStar.Bytes.lbytes @x0) (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x0))
    :pattern ((FStar.Bytes.lbytes @x0))
    :qid equation_FStar.Bytes.lbytes))
  :named equation_FStar.Bytes.lbytes))
; haseq for Tm_refine_71ea40360194fe02ee1272538c9cacbc
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-76,43); use=FStar.Bytes.fsti(76,22-76,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x0))))
    :qid haseqTm_refine_71ea40360194fe02ee1272538c9cacbc))
  :named haseqTm_refine_71ea40360194fe02ee1272538c9cacbc))
; Lemma: FStar.Bytes.empty_unique
;;; Fact-ids: Name FStar.Bytes.empty_unique; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(84,12-84,24); use=FStar.Bytes.fsti(84,12-84,24)
      (= (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 0)))
     ;; def=FStar.Bytes.fsti(84,29-84,44); use=FStar.Bytes.fsti(84,29-84,44)
     (= @x0 (FStar.Bytes.empty_bytes Dummy_value)))
    :pattern ((FStar.Bytes.len @x0))
    :qid lemma_FStar.Bytes.empty_unique))
  :named lemma_FStar.Bytes.empty_unique))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-76,43); use=FStar.Bytes.fsti(76,22-76,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(76,30-76,42)
      (= (FStar.UInt32.v (FStar.Bytes.len @x1)) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x2)))
    :qid refinement_interpretation_Tm_refine_71ea40360194fe02ee1272538c9cacbc))
  :named refinement_interpretation_Tm_refine_71ea40360194fe02ee1272538c9cacbc))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-76,43); use=FStar.Bytes.fsti(76,22-76,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_71ea40360194fe02ee1272538c9cacbc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_71ea40360194fe02ee1272538c9cacbc))
  :named refinement_kinding_Tm_refine_71ea40360194fe02ee1272538c9cacbc))
; free var typing
;;; Fact-ids: Name FStar.Bytes.empty_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(81,4-81,15); use=FStar.Bytes.fsti(81,4-81,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Bytes.empty_bytes @u0) (FStar.Bytes.lbytes (BoxInt 0)))
    :pattern ((FStar.Bytes.empty_bytes @u0))
    :qid typing_FStar.Bytes.empty_bytes))
  :named typing_FStar.Bytes.empty_bytes))
; free var typing
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(76,5-76,11); use=FStar.Bytes.fsti(76,5-76,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.Bytes.lbytes @x0) (Tm_type U_zero)))
    :pattern ((FStar.Bytes.lbytes @x0))
    :qid typing_FStar.Bytes.lbytes))
  :named typing_FStar.Bytes.lbytes))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0ec0d5af579319902ba14f8e38d7f020 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named refinement_kinding_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(90,13-90,33)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x2)))
    :qid refinement_interpretation_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named refinement_interpretation_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
; haseq for Tm_refine_0ec0d5af579319902ba14f8e38d7f020
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0))))
    :qid haseqTm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named haseqTm_refine_0ec0d5af579319902ba14f8e38d7f020))
; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (pos: FStar.UInt32.t{FStar.UInt32.v pos < FStar.UInt32.v (FStar.Bytes.len b)})
;   (y: FStar.UInt8.t).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;     FStar.Bytes.reveal b == any_result ==>
;     FStar.UInt.size (FStar.UInt32.v pos) 32 ==>
;     FStar.UInt32.v pos >= 0 /\ FStar.UInt32.v pos < FStar.Seq.Base.length (FStar.Bytes.reveal b)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.get’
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
   ;; def=FStar.Bytes.fsti(88,0-93,60); use=FStar.Bytes.fsti(88,0-93,60)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0))
       (HasType @x2 (FStar.UInt8.t Dummy_value)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(89,6-91,14)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
          ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Bytes.fsti(89,6-91,14)
          (= (FStar.Bytes.reveal @x0) @x3)
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(89,6-91,14)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(89,6-91,14)
           (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Bytes.fsti(89,6-91,14)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(93,47-93,58)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(89,6-91,14)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Bytes.fsti(93,47-93,58)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Bytes.fsti(89,6-91,14)
           (<
            (BoxInt_proj_0 (FStar.UInt32.v @x1))
            (BoxInt_proj_0
             (FStar.Seq.Base.length U_zero (FStar.UInt8.t Dummy_value) (FStar.Bytes.reveal @x0)))))))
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

; QUERY ID: (FStar.Bytes.get, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a26289dd1ed96c11636852c43782f4cd (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(97,27-97,48); use=FStar.Bytes.fsti(97,27-97,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a26289dd1ed96c11636852c43782f4cd))
  :named refinement_kinding_Tm_refine_a26289dd1ed96c11636852c43782f4cd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(97,27-97,48); use=FStar.Bytes.fsti(97,27-97,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(97,34-97,46); use=FStar.Bytes.fsti(97,34-97,46)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x2)))
    :qid refinement_interpretation_Tm_refine_a26289dd1ed96c11636852c43782f4cd))
  :named refinement_interpretation_Tm_refine_a26289dd1ed96c11636852c43782f4cd))
; haseq for Tm_refine_a26289dd1ed96c11636852c43782f4cd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(97,27-97,48); use=FStar.Bytes.fsti(97,27-97,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0))))
    :qid haseqTm_refine_a26289dd1ed96c11636852c43782f4cd))
  :named haseqTm_refine_a26289dd1ed96c11636852c43782f4cd))

; Encoding query formula : forall (b: FStar.Bytes.bytes) (i: Prims.nat{i < FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Could not prove post-condition *)
;   (i >= 0 /\ i < FStar.UInt32.v (FStar.Bytes.len b) ==> FStar.UInt.size i 32) /\
;   (forall (any_result: i: Prims.nat{i < FStar.UInt32.v (FStar.Bytes.len b)}).
;       i == any_result ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = i ==>
;           FStar.UInt32.uint_to_t i == pure_result ==>
;           FStar.UInt32.v (FStar.UInt32.uint_to_t i) < FStar.UInt32.v (FStar.Bytes.len b)))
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(97,51-97,74)
      (and
       (implies
        ;; def=FStar.Bytes.fsti(97,34-97,46); use=FStar.Bytes.fsti(97,72-97,73)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(97,72-97,73)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.Bytes.fsti(97,34-97,46); use=FStar.Bytes.fsti(97,72-97,73)
         (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(97,72-97,73)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(97,72-97,73)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(97,72-97,73)
          (FStar.UInt.size @x1 (BoxInt 32)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(97,51-97,74)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_a26289dd1ed96c11636852c43782f4cd @x0))
           ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Bytes.fsti(97,51-97,74)
           (= @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(97,62-97,71)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Bytes.fsti(97,62-97,71)
              (= (FStar.UInt32.v @x3) @x1)
              ;; def=FStar.Bytes.fsti(90,5-97,74); use=FStar.Bytes.fsti(97,51-97,74)
              (= (FStar.UInt32.uint_to_t @x1) @x3))
             ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(97,57-97,74)
             (or
              label_2
              ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(97,57-97,74)
              (<
               (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt32.uint_to_t @x1)))
               (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))))))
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

; QUERY ID: (FStar.Bytes.index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.get (Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun Tm_refine_0ec0d5af579319902ba14f8e38d7f020 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_9541a1759993057986ea004c568089fc (Term Term) Term)
; haseq for Tm_refine_0ec0d5af579319902ba14f8e38d7f020
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0))))
    :qid haseqTm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named haseqTm_refine_0ec0d5af579319902ba14f8e38d7f020))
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
; haseq for Tm_refine_9541a1759993057986ea004c568089fc
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-37,20); use=FStar.Bytes.fsti(91,10-91,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9541a1759993057986ea004c568089fc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9541a1759993057986ea004c568089fc @x0 @x1))))
    :qid haseqTm_refine_9541a1759993057986ea004c568089fc))
  :named haseqTm_refine_9541a1759993057986ea004c568089fc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(90,13-90,33)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x2)))
    :qid refinement_interpretation_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named refinement_interpretation_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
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
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-37,20); use=FStar.Bytes.fsti(91,10-91,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9541a1759993057986ea004c568089fc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Bytes.fsti(93,23-93,58); use=FStar.Bytes.fsti(93,23-93,58)
      (=
       @x1
       (FStar.Seq.Base.index
        U_zero
        (FStar.UInt8.t Dummy_value)
        (FStar.Bytes.reveal @x2)
        (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9541a1759993057986ea004c568089fc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9541a1759993057986ea004c568089fc))
  :named refinement_interpretation_Tm_refine_9541a1759993057986ea004c568089fc))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(90,5-90,34); use=FStar.Bytes.fsti(90,5-90,34)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
  :named refinement_kinding_Tm_refine_0ec0d5af579319902ba14f8e38d7f020))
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
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-37,20); use=FStar.Bytes.fsti(91,10-91,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9541a1759993057986ea004c568089fc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9541a1759993057986ea004c568089fc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9541a1759993057986ea004c568089fc))
  :named refinement_kinding_Tm_refine_9541a1759993057986ea004c568089fc))
; free var typing
;;; Fact-ids: Name FStar.Bytes.get; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(88,4-88,7); use=FStar.Bytes.fsti(88,4-88,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Bytes.bytes Dummy_value))
      (HasType @x1 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0)))
     (HasType (FStar.Bytes.get @x0 @x1) (Tm_refine_9541a1759993057986ea004c568089fc @x0 @x1)))
    :pattern ((FStar.Bytes.get @x0 @x1))
    :qid typing_FStar.Bytes.get))
  :named typing_FStar.Bytes.get))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (b1: FStar.Bytes.bytes) (b2: FStar.Bytes.bytes).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.UInt.uint_t 32) /\
;   (FStar.UInt32.v (FStar.Bytes.len b1) = FStar.UInt32.v (FStar.Bytes.len b2) ==>
;     (forall (i: FStar.UInt32.t{FStar.UInt32.v i < FStar.UInt32.v (FStar.Bytes.len b1)})
;         (pure_result: FStar.UInt8.t).
;         pure_result == FStar.Seq.Base.index (FStar.Bytes.reveal b1) (FStar.UInt32.v i) ==>
;         FStar.Bytes.get b1 i == pure_result ==>
;         FStar.UInt32.v i < FStar.UInt32.v (FStar.Bytes.len b1) ==>
;         FStar.UInt32.v i < FStar.UInt32.v (FStar.Bytes.len b2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal’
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
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (FStar.Bytes.bytes Dummy_value)))
      ;; def=FStar.Bytes.fsti(100,2-101,86); use=FStar.Bytes.fsti(100,2-101,86)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.Bytes.fsti(100,2-100,8)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.Bytes.fsti(100,2-100,8)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.Bytes.fsti(100,2-100,8)
         (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 32)))))
       (implies
        ;; def=FStar.Bytes.fsti(100,2-100,23); use=FStar.Bytes.fsti(100,2-100,23)
        (= (FStar.UInt32.v (FStar.Bytes.len @x0)) (FStar.UInt32.v (FStar.Bytes.len @x1)))
        ;; def=FStar.Bytes.fsti(100,2-101,86); use=FStar.Bytes.fsti(100,2-101,86)
        (forall ((@x2 Term) (@x3 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_refine_0ec0d5af579319902ba14f8e38d7f020 @x0))
            (HasType @x3 (FStar.UInt8.t Dummy_value))
            ;; def=FStar.Bytes.fsti(93,23-93,58); use=FStar.Bytes.fsti(101,71-101,73)
            (=
             @x3
             (FStar.Seq.Base.index
              U_zero
              (FStar.UInt8.t Dummy_value)
              (FStar.Bytes.reveal @x0)
              (FStar.UInt32.v @x2)))
            ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(101,2-101,86)
            (= (FStar.Bytes.get @x0 @x2) @x3)
            ;; def=FStar.Bytes.fsti(101,17-101,36); use=FStar.Bytes.fsti(101,83-101,84)
            (<
             (BoxInt_proj_0 (FStar.UInt32.v @x2))
             (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
           ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(101,83-101,84)
           (or
            label_2
            ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(101,83-101,84)
            (<
             (BoxInt_proj_0 (FStar.UInt32.v @x2))
             (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))))))
          :qid @query.1)))))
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

; QUERY ID: (FStar.Bytes.equal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lt (Term Term Term) Term)
(declare-fun FStar.UInt32.lt (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
; Equation for FStar.UInt.lt
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lt @x0 @x1 @x2) (Prims.op_LessThan @x1 @x2))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid equation_FStar.UInt.lt))
  :named equation_FStar.UInt.lt))
; Equation for FStar.UInt32.lt
;;; Fact-ids: Name FStar.UInt32.lt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(246,4-246,6); use=FStar.UInt32.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.lt @x0 @x1)
     (FStar.UInt.lt (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.lt @x0 @x1))
    :qid equation_FStar.UInt32.lt))
  :named equation_FStar.UInt32.lt))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid typing_FStar.UInt.lt))
  :named typing_FStar.UInt.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt32.lt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(246,4-246,6); use=FStar.UInt32.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.lt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.lt @x0 @x1))
    :qid typing_FStar.UInt32.lt))
  :named typing_FStar.UInt32.lt))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named refinement_kinding_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(113,45-113,53); use=FStar.Bytes.fsti(113,45-113,53)
      (BoxBool_proj_0 (FStar.UInt32.lt @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x2)))
    :qid refinement_interpretation_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named refinement_interpretation_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
; haseq for Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0))))
    :qid haseqTm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named haseqTm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
; Encoding query formula : forall (len: FStar.UInt32.t) (v: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   (FStar.UInt.size (FStar.UInt32.v len) 32 ==> FStar.UInt32.v len >= 0) /\
;   (forall (b: FStar.Bytes.lbytes (FStar.UInt32.v len)) (i: FStar.UInt32.t{FStar.UInt32.lt i len}).
;       (* - Subtyping check failed\n  - Expected type pos: u32{FStar.UInt32.v pos < length b}\n    got type i: u32{i <^ len} *)
;       FStar.UInt32.lt i len ==> FStar.UInt32.v i < FStar.UInt32.v (FStar.Bytes.len b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.create’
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
   ;; def=FStar.Bytes.fsti(110,0-113,85); use=FStar.Bytes.fsti(110,0-113,85)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt8.t Dummy_value)))
      ;; def=FStar.Bytes.fsti(111,8-113,85); use=FStar.Bytes.fsti(111,8-113,85)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(113,14-113,25)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(113,14-113,25)
         (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(113,14-113,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(113,14-113,25)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Bytes.fsti(111,8-113,85); use=FStar.Bytes.fsti(111,8-113,85)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
           (HasType @x3 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0))
           ;; def=FStar.Bytes.fsti(113,45-113,53); use=FStar.Bytes.fsti(113,77-113,78)
           (BoxBool_proj_0 (FStar.UInt32.lt @x3 @x0)))
          ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(113,77-113,78)
          (or
           label_2
           ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(113,77-113,78)
           (<
            (BoxInt_proj_0 (FStar.UInt32.v @x3))
            (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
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

; QUERY ID: (FStar.Bytes.create, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_17fbf77bf2318bcf8a5e44629ba30176 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_17fbf77bf2318bcf8a5e44629ba30176 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(116,12-116,44); use=FStar.Bytes.fsti(116,12-116,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,19-116,42)
      (Valid
       ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,19-116,42)
       (FStar.UInt.size @x1 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
    :qid refinement_interpretation_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
  :named refinement_interpretation_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
; haseq for Tm_refine_17fbf77bf2318bcf8a5e44629ba30176
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_17fbf77bf2318bcf8a5e44629ba30176))
; Encoding query formula : forall (n: Prims.nat{FStar.UInt.size n 32}) (v: FStar.UInt8.t).
;   (* - Could not prove post-condition *) n >= 0 /\ FStar.UInt.size n 32 ==> FStar.UInt.size n 32
; Context: While encoding a query
; While typechecking the top-level declaration ‘let create_’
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
       (HasType @x0 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176)
       (HasType @x1 (FStar.UInt8.t Dummy_value))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(116,71-116,72)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,71-116,72)
       (Valid
        ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,71-116,72)
        (FStar.UInt.size @x0 (BoxInt 32))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(116,71-116,72)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(116,71-116,72)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(116,71-116,72)
        (FStar.UInt.size @x0 (BoxInt 32)))))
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

; QUERY ID: (FStar.Bytes.create_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 (Term) Term)
; haseq for Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743
;;; Fact-ids: Name FStar.Bytes.create; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0))))
    :qid haseqTm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named haseqTm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.create; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(113,45-113,53); use=FStar.Bytes.fsti(113,45-113,53)
      (BoxBool_proj_0 (FStar.UInt32.lt @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x2)))
    :qid refinement_interpretation_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named refinement_interpretation_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.create; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(113,33-113,56); use=FStar.Bytes.fsti(113,33-113,56)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
  :named refinement_kinding_Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; i: U32.t{U32.lt i len} -> U8.t
(declare-fun Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a (Term) Term)
; kinding_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-120,29); use=FStar.Bytes.fsti(120,8-120,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))
  :named kinding_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-120,29); use=FStar.Bytes.fsti(120,8-120,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x2)))
    :qid FStar.Bytes_pre_typing_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))
  :named FStar.Bytes_pre_typing_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))
; interpretation_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(37,16-120,29); use=FStar.Bytes.fsti(120,8-120,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x1))
     (and
      ;; def=FStar.Bytes.fsti(37,16-120,29); use=FStar.Bytes.fsti(120,8-120,37)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x1))
         (HasType (ApplyTT @x0 @x2) (FStar.UInt8.t Dummy_value)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Bytes_interpretation_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x1)))
    :qid FStar.Bytes_interpretation_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))
  :named FStar.Bytes_interpretation_Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a))

; Encoding query formula : forall (len: FStar.UInt32.t) (f: (i: FStar.UInt32.t{FStar.UInt32.lt i len} -> FStar.UInt8.t)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   (FStar.UInt.size (FStar.UInt32.v len) 32 ==> FStar.UInt32.v len >= 0) /\
;   (forall (b: FStar.Bytes.lbytes (FStar.UInt32.v len)) (i: FStar.UInt32.t{FStar.UInt32.lt i len}).
;       (* - Subtyping check failed\n  - Expected type pos: u32{FStar.UInt32.v pos < length b}\n    got type i: u32{i <^ len} *)
;       FStar.UInt32.lt i len ==> FStar.UInt32.v i < FStar.UInt32.v (FStar.Bytes.len b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.init’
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
   ;; def=FStar.Bytes.fsti(118,0-121,87); use=FStar.Bytes.fsti(118,0-121,87)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 (Tm_arrow_c41927ea4270a22fbf3b6374fc0c969a @x0)))
      ;; def=FStar.Bytes.fsti(119,8-121,87); use=FStar.Bytes.fsti(119,8-121,87)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(121,14-121,25)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(121,14-121,25)
         (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(121,14-121,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(121,14-121,25)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Bytes.fsti(119,8-121,87); use=FStar.Bytes.fsti(119,8-121,87)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
           (HasType @x3 (Tm_refine_5ac5e5c81f0ca9a125077a9b7afb2743 @x0))
           ;; def=FStar.Bytes.fsti(121,45-121,53); use=FStar.Bytes.fsti(121,77-121,78)
           (BoxBool_proj_0 (FStar.UInt32.lt @x3 @x0)))
          ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(121,77-121,78)
          (or
           label_2
           ;; def=FStar.Bytes.fsti(90,13-90,33); use=FStar.Bytes.fsti(121,77-121,78)
           (<
            (BoxInt_proj_0 (FStar.UInt32.v @x3))
            (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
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

; QUERY ID: (FStar.Bytes.init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lte (Term Term Term) Term)
(declare-fun FStar.UInt32.lte (Term Term) Term)
; Equation for FStar.UInt.lte
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lte @x0 @x1 @x2) (Prims.op_LessThanOrEqual @x1 @x2))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid equation_FStar.UInt.lte))
  :named equation_FStar.UInt.lte))
; Equation for FStar.UInt32.lte
;;; Fact-ids: Name FStar.UInt32.lte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(249,4-249,7); use=FStar.UInt32.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.lte @x0 @x1)
     (FStar.UInt.lte (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.lte @x0 @x1))
    :qid equation_FStar.UInt32.lte))
  :named equation_FStar.UInt32.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid typing_FStar.UInt.lte))
  :named typing_FStar.UInt.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt32.lte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(249,4-249,7); use=FStar.UInt32.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.lte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.lte @x0 @x1))
    :qid typing_FStar.UInt32.lte))
  :named typing_FStar.UInt32.lte))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_93c6928c0660bb845c23f0c4c2a68984 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(142,5-142,48); use=FStar.Bytes.fsti(142,5-142,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93c6928c0660bb845c23f0c4c2a68984))
  :named refinement_kinding_Tm_refine_93c6928c0660bb845c23f0c4c2a68984))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(142,5-142,48); use=FStar.Bytes.fsti(142,5-142,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(142,16-142,23); use=FStar.Bytes.fsti(142,16-142,23)
      (BoxBool_proj_0 (FStar.UInt32.lte @x2 @x1))
      ;; def=FStar.Bytes.fsti(142,28-142,47); use=FStar.Bytes.fsti(142,28-142,47)
      (<=
       (BoxInt_proj_0 (FStar.UInt32.v @x1))
       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_93c6928c0660bb845c23f0c4c2a68984))
  :named refinement_interpretation_Tm_refine_93c6928c0660bb845c23f0c4c2a68984))
; haseq for Tm_refine_93c6928c0660bb845c23f0c4c2a68984
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(142,5-142,48); use=FStar.Bytes.fsti(142,5-142,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x0 @x1))))
    :qid haseqTm_refine_93c6928c0660bb845c23f0c4c2a68984))
  :named haseqTm_refine_93c6928c0660bb845c23f0c4c2a68984))
; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (s: FStar.UInt32.t)
;   (e:
;   FStar.UInt32.t{FStar.UInt32.lte s e /\ FStar.UInt32.v e <= FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (r: FStar.Bytes.bytes) (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;     FStar.Bytes.reveal r == any_result ==>
;     (forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;         FStar.Bytes.reveal b == any_result ==>
;         (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.UInt32.v s ==>
;             FStar.UInt.size (FStar.UInt32.v e) 32 ==>
;             FStar.UInt32.v e >= 0 /\
;             FStar.UInt32.v s <= FStar.UInt32.v e &&
;             FStar.UInt32.v e <= FStar.Seq.Base.length (FStar.Bytes.reveal b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.slice’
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
   ;; def=FStar.Bytes.fsti(139,0-143,66); use=FStar.Bytes.fsti(139,0-143,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_93c6928c0660bb845c23f0c4c2a68984 @x1 @x0)))
      ;; def=FStar.Bytes.fsti(140,6-143,66); use=FStar.Bytes.fsti(140,6-143,66)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Bytes.bytes Dummy_value))
          (HasType @x4 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
          ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(143,5-143,66)
          (= (FStar.Bytes.reveal @x3) @x4))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(143,5-143,66)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
             ;; def=FStar.Seq.Base.fsti(64,23-64,24); use=FStar.Bytes.fsti(143,5-143,66)
             (= (FStar.Bytes.reveal @x0) @x5))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(143,5-143,66)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(143,46-143,55)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(143,46-143,55)
               (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(143,46-143,55)
              (or
               label_1
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(143,46-143,55)
               (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(143,5-143,66)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(143,5-143,66)
                 (= @x6 (FStar.UInt32.v @x1))
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(143,56-143,65)
                 (Valid
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(143,56-143,65)
                  (FStar.UInt.size (FStar.UInt32.v @x2) (BoxInt 32))))
                ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Bytes.fsti(143,56-143,65)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(143,56-143,65)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(143,56-143,65)
                  (>= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=FStar.Bytes.fsti(143,56-143,65); use=FStar.Bytes.fsti(143,56-143,65)
                 (or
                  label_3
                  (BoxBool_proj_0
                   (Prims.op_LessThanOrEqual (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))))
                 ;; def=FStar.Bytes.fsti(143,56-143,65); use=FStar.Bytes.fsti(143,56-143,65)
                 (or
                  label_4
                  (BoxBool_proj_0
                   (Prims.op_LessThanOrEqual
                    (FStar.UInt32.v @x2)
                    (FStar.Seq.Base.length
                     U_zero
                     (FStar.UInt8.t Dummy_value)
                     (FStar.Bytes.reveal @x0)))))))
               :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bytes.slice, 1)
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
(declare-fun Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(144,21-144,53); use=FStar.Bytes.fsti(144,21-144,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4))
  :named refinement_kinding_Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(144,21-144,53); use=FStar.Bytes.fsti(144,21-144,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(144,28-144,34); use=FStar.Bytes.fsti(144,28-144,34)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Bytes.fsti(144,38-144,51); use=FStar.Bytes.fsti(144,38-144,51)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4))
  :named refinement_interpretation_Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4))
; haseq for Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(144,21-144,53); use=FStar.Bytes.fsti(144,21-144,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x0 @x1))))
    :qid haseqTm_refine_1c8d4b8e7c04d9fb230960845a3629f4))
  :named haseqTm_refine_1c8d4b8e7c04d9fb230960845a3629f4))

; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (s: Prims.nat)
;   (e: Prims.nat{s <= e /\ e <= FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Could not prove post-condition *)
;   (s >= 0 ==> FStar.UInt.size s 32) /\
;   (forall (any_result: Prims.nat).
;       s == any_result ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = s ==>
;           FStar.UInt32.uint_to_t s == pure_result ==>
;           (e >= 0 /\ (s <= e) /\ (e <= FStar.UInt32.v (FStar.Bytes.len b)) ==> FStar.UInt.size e 32) /\
;           (forall (any_result: e: Prims.nat{s <= e /\ e <= FStar.UInt32.v (FStar.Bytes.len b)}).
;               e == any_result ==>
;               (forall (pure_result: FStar.UInt32.t).
;                   FStar.UInt32.v pure_result = e ==>
;                   FStar.UInt32.uint_to_t e == pure_result ==>
;                   FStar.UInt32.lte (FStar.UInt32.uint_to_t s) (FStar.UInt32.uint_to_t e) /\
;                   FStar.UInt32.v (FStar.UInt32.uint_to_t e) <= FStar.UInt32.v (FStar.Bytes.len b))))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slice_’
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
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x1 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(144,56-144,99)
      (and
       (implies
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(144,79-144,80)
        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,79-144,80)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,79-144,80)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,79-144,80)
          (FStar.UInt.size @x1 (BoxInt 32)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(144,56-144,99)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nat)
           ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Bytes.fsti(144,56-144,99)
           (= @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(144,69-144,78)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Bytes.fsti(144,69-144,78)
              (= (FStar.UInt32.v @x4) @x1)
              ;; def=FStar.Bytes.fsti(141,5-144,81); use=FStar.Bytes.fsti(144,56-144,99)
              (= (FStar.UInt32.uint_to_t @x1) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(144,56-144,99)
             (and
              (implies
               ;; def=FStar.Bytes.fsti(144,28-144,51); use=FStar.Bytes.fsti(144,97-144,98)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(144,97-144,98)
                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=FStar.Bytes.fsti(144,28-144,34); use=FStar.Bytes.fsti(144,97-144,98)
                (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))
                ;; def=FStar.Bytes.fsti(144,38-144,51); use=FStar.Bytes.fsti(144,97-144,98)
                (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,97-144,98)
               (or
                label_2
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,97-144,98)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(144,97-144,98)
                 (FStar.UInt.size @x2 (BoxInt 32)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(144,56-144,99)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Tm_refine_1c8d4b8e7c04d9fb230960845a3629f4 @x1 @x0))
                  ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Bytes.fsti(144,56-144,99)
                  (= @x2 @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(144,87-144,96)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Bytes.fsti(144,87-144,96)
                     (= (FStar.UInt32.v @x6) @x2)
                     ;; def=FStar.Bytes.fsti(142,5-144,99); use=FStar.Bytes.fsti(144,56-144,99)
                     (= (FStar.UInt32.uint_to_t @x2) @x6))
                    ;; def=FStar.Bytes.fsti(142,11-142,47); use=FStar.Bytes.fsti(144,82-144,99)
                    (and
                     ;; def=FStar.Bytes.fsti(142,16-142,23); use=FStar.Bytes.fsti(144,82-144,99)
                     (or
                      label_3
                      ;; def=FStar.Bytes.fsti(142,16-142,23); use=FStar.Bytes.fsti(144,82-144,99)
                      (BoxBool_proj_0
                       (FStar.UInt32.lte (FStar.UInt32.uint_to_t @x1) (FStar.UInt32.uint_to_t @x2))))
                     ;; def=FStar.Bytes.fsti(142,28-142,47); use=FStar.Bytes.fsti(144,82-144,99)
                     (or
                      label_4
                      ;; def=FStar.Bytes.fsti(142,28-142,47); use=FStar.Bytes.fsti(144,82-144,99)
                      (<=
                       (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt32.uint_to_t @x2)))
                       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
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

; QUERY ID: (FStar.Bytes.slice_, 1)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(149,5-149,41); use=FStar.Bytes.fsti(149,5-149,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_409ccb62c6480b2d9faff66bee0eeac7))
  :named refinement_kinding_Tm_refine_409ccb62c6480b2d9faff66bee0eeac7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(149,5-149,41); use=FStar.Bytes.fsti(149,5-149,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(149,11-149,40); use=FStar.Bytes.fsti(149,11-149,40)
      (<=
       (BoxInt_proj_0 (Prims.op_Addition (FStar.UInt32.v @x2) (FStar.UInt32.v @x1)))
       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_409ccb62c6480b2d9faff66bee0eeac7))
  :named refinement_interpretation_Tm_refine_409ccb62c6480b2d9faff66bee0eeac7))
; haseq for Tm_refine_409ccb62c6480b2d9faff66bee0eeac7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(149,5-149,41); use=FStar.Bytes.fsti(149,5-149,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x0 @x1))))
    :qid haseqTm_refine_409ccb62c6480b2d9faff66bee0eeac7))
  :named haseqTm_refine_409ccb62c6480b2d9faff66bee0eeac7))
; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (s: FStar.UInt32.t)
;   (l: FStar.UInt32.t{FStar.UInt32.v s + FStar.UInt32.v l <= FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (r: FStar.Bytes.bytes) (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;     FStar.Bytes.reveal r == any_result ==>
;     (forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;         FStar.Bytes.reveal b == any_result ==>
;         (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.UInt32.v s ==>
;             FStar.UInt32.v s + FStar.UInt32.v l >= 0 /\
;             FStar.UInt32.v s <= FStar.UInt32.v s + FStar.UInt32.v l &&
;             FStar.UInt32.v s + FStar.UInt32.v l <= FStar.Seq.Base.length (FStar.Bytes.reveal b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.sub’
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
   ;; def=FStar.Bytes.fsti(146,0-150,76); use=FStar.Bytes.fsti(146,0-150,76)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_409ccb62c6480b2d9faff66bee0eeac7 @x1 @x0)))
      ;; def=FStar.Bytes.fsti(147,6-150,76); use=FStar.Bytes.fsti(147,6-150,76)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Bytes.bytes Dummy_value))
          (HasType @x4 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
          ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(150,5-150,76)
          (= (FStar.Bytes.reveal @x3) @x4))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(150,5-150,76)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
             ;; def=FStar.Seq.Base.fsti(64,23-64,24); use=FStar.Bytes.fsti(150,5-150,76)
             (= (FStar.Bytes.reveal @x0) @x5))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(150,5-150,76)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(150,46-150,55)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(150,46-150,55)
               (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(150,46-150,55)
              (or
               label_1
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(150,46-150,55)
               (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(150,5-150,76)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(150,5-150,76)
                 (= @x6 (FStar.UInt32.v @x1)))
                ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Bytes.fsti(150,56-150,75)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(150,56-150,75)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(150,56-150,75)
                  (>=
                   (BoxInt_proj_0 (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)))
                   (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=FStar.Bytes.fsti(150,56-150,75); use=FStar.Bytes.fsti(150,56-150,75)
                 (or
                  label_3
                  (BoxBool_proj_0
                   (Prims.op_LessThanOrEqual
                    (FStar.UInt32.v @x1)
                    (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)))))
                 ;; def=FStar.Bytes.fsti(150,56-150,75); use=FStar.Bytes.fsti(150,56-150,75)
                 (or
                  label_4
                  (BoxBool_proj_0
                   (Prims.op_LessThanOrEqual
                    (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                    (FStar.Seq.Base.length
                     U_zero
                     (FStar.UInt8.t Dummy_value)
                     (FStar.Bytes.reveal @x0)))))))
               :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bytes.sub, 1)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ac6edb774778b9994c24a58478b5d708 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(154,5-154,31); use=FStar.Bytes.fsti(154,5-154,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ac6edb774778b9994c24a58478b5d708))
  :named refinement_kinding_Tm_refine_ac6edb774778b9994c24a58478b5d708))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(154,5-154,31); use=FStar.Bytes.fsti(154,5-154,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(154,11-154,30); use=FStar.Bytes.fsti(154,11-154,30)
      (<=
       (BoxInt_proj_0 (FStar.UInt32.v @x1))
       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x2)))
    :qid refinement_interpretation_Tm_refine_ac6edb774778b9994c24a58478b5d708))
  :named refinement_interpretation_Tm_refine_ac6edb774778b9994c24a58478b5d708))
; haseq for Tm_refine_ac6edb774778b9994c24a58478b5d708
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(154,5-154,31); use=FStar.Bytes.fsti(154,5-154,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x0))))
    :qid haseqTm_refine_ac6edb774778b9994c24a58478b5d708))
  :named haseqTm_refine_ac6edb774778b9994c24a58478b5d708))
; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (k: FStar.UInt32.t{FStar.UInt32.v k <= FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (p: FStar.Bytes.bytes & FStar.Bytes.bytes) (b: FStar.Bytes.bytes & FStar.Bytes.bytes).
;     p == b ==>
;     (forall (b: FStar.Bytes.bytes) (b: FStar.Bytes.bytes).
;         b == (b, b) ==>
;         (forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t & FStar.Seq.Base.seq FStar.UInt8.t).
;             (FStar.Bytes.reveal b, FStar.Bytes.reveal b) == any_result ==>
;             (forall (any_result: FStar.Seq.Base.seq FStar.UInt8.t).
;                 FStar.Bytes.reveal b == any_result ==>
;                 FStar.UInt.size (FStar.UInt32.v k) 32 ==>
;                 FStar.UInt32.v k >= 0 /\
;                 (0 <= FStar.UInt32.v k) /\
;                 (FStar.UInt32.v k <= FStar.Seq.Base.length (FStar.Bytes.reveal b)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.split’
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
   ;; def=FStar.Bytes.fsti(152,0-157,60); use=FStar.Bytes.fsti(152,0-157,60)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (Tm_refine_ac6edb774778b9994c24a58478b5d708 @x0)))
      ;; def=FStar.Bytes.fsti(153,6-157,60); use=FStar.Bytes.fsti(153,6-157,60)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType
           @x2
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            (FStar.Bytes.bytes Dummy_value)
            (FStar.Bytes.bytes Dummy_value)))
          (HasType
           @x3
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            (FStar.Bytes.bytes Dummy_value)
            (FStar.Bytes.bytes Dummy_value)))
          ;; def=FStar.Bytes.fsti(155,5-156,13); use=FStar.Bytes.fsti(156,9-156,17)
          (= @x2 @x3))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Bytes.fsti(155,5-157,60)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (FStar.Bytes.bytes Dummy_value))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Bytes.fsti(155,5-157,60)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (FStar.Bytes.bytes Dummy_value))
                ;; def=FStar.Bytes.fsti(156,9-156,13); use=FStar.Bytes.fsti(156,9-156,13)
                (=
                 @x3
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  (FStar.Bytes.bytes Dummy_value)
                  (FStar.Bytes.bytes Dummy_value)
                  @x4
                  @x5)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(155,5-157,60)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType
                    @x6
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     U_zero
                     (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value))
                     (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value))))
                   ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(155,5-157,60)
                   (=
                    (FStar.Pervasives.Native.Mktuple2
                     U_zero
                     U_zero
                     (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value))
                     (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value))
                     (FStar.Bytes.reveal @x4)
                     (FStar.Bytes.reveal @x5))
                    @x6))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(155,5-157,60)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (FStar.Seq.Base.seq U_zero (FStar.UInt8.t Dummy_value)))
                      ;; def=FStar.Seq.Properties.fsti(56,21-56,22); use=FStar.Bytes.fsti(155,5-157,60)
                      (= (FStar.Bytes.reveal @x0) @x7)
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(157,50-157,59)
                      (Valid
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(157,50-157,59)
                       (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
                     ;; def=FStar.Seq.Properties.fsti(56,37-56,62); use=FStar.Bytes.fsti(157,50-157,59)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(157,50-157,59)
                      (or
                       label_1
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(157,50-157,59)
                       (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Bytes.fsti(157,50-157,59)
                      (or
                       label_2
                       ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Bytes.fsti(157,50-157,59)
                       (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.UInt32.v @x1))))
                      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Bytes.fsti(157,50-157,59)
                      (or
                       label_3
                       ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Bytes.fsti(157,50-157,59)
                       (<=
                        (BoxInt_proj_0 (FStar.UInt32.v @x1))
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length
                          U_zero
                          (FStar.UInt8.t Dummy_value)
                          (FStar.Bytes.reveal @x0)))))))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bytes.split, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe06514f0dc5952abb788caab3603518 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(159,20-159,68); use=FStar.Bytes.fsti(159,20-159,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe06514f0dc5952abb788caab3603518))
  :named refinement_kinding_Tm_refine_fe06514f0dc5952abb788caab3603518))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(159,20-159,68); use=FStar.Bytes.fsti(159,20-159,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe06514f0dc5952abb788caab3603518 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(159,27-159,50); use=FStar.Bytes.fsti(159,27-159,50)
      (Valid
       ;; def=FStar.Bytes.fsti(159,27-159,50); use=FStar.Bytes.fsti(159,27-159,50)
       (FStar.UInt.size @x1 (BoxInt 32)))
      ;; def=FStar.Bytes.fsti(159,54-159,66); use=FStar.Bytes.fsti(159,54-159,66)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe06514f0dc5952abb788caab3603518 @x2)))
    :qid refinement_interpretation_Tm_refine_fe06514f0dc5952abb788caab3603518))
  :named refinement_interpretation_Tm_refine_fe06514f0dc5952abb788caab3603518))
; haseq for Tm_refine_fe06514f0dc5952abb788caab3603518
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(159,20-159,68); use=FStar.Bytes.fsti(159,20-159,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0))))
    :qid haseqTm_refine_fe06514f0dc5952abb788caab3603518))
  :named haseqTm_refine_fe06514f0dc5952abb788caab3603518))

; Encoding query formula : forall (b: FStar.Bytes.bytes)
;   (k: Prims.nat{FStar.UInt.size k 32 /\ k < FStar.UInt32.v (FStar.Bytes.len b)}).
;   (* - Could not prove post-condition *)
;   (k >= 0 /\ FStar.UInt.size k 32 /\ (k < FStar.UInt32.v (FStar.Bytes.len b)) ==>
;     FStar.UInt.size k 32) /\
;   (forall (any_result: k: Prims.nat{FStar.UInt.size k 32 /\ k < FStar.UInt32.v (FStar.Bytes.len b)})
;     .
;       k == any_result ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = k ==>
;           FStar.UInt32.uint_to_t k == pure_result ==>
;           FStar.UInt32.v (FStar.UInt32.uint_to_t k) <= FStar.UInt32.v (FStar.Bytes.len b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split_’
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
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(159,71-159,96)
      (and
       (implies
        ;; def=FStar.Bytes.fsti(159,27-159,66); use=FStar.Bytes.fsti(159,94-159,95)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(159,94-159,95)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.Bytes.fsti(159,27-159,50); use=FStar.Bytes.fsti(159,94-159,95)
         (Valid
          ;; def=FStar.Bytes.fsti(159,27-159,50); use=FStar.Bytes.fsti(159,94-159,95)
          (FStar.UInt.size @x1 (BoxInt 32)))
         ;; def=FStar.Bytes.fsti(159,54-159,66); use=FStar.Bytes.fsti(159,94-159,95)
         (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(159,94-159,95)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(159,94-159,95)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(159,94-159,95)
          (FStar.UInt.size @x1 (BoxInt 32)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(159,71-159,96)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_fe06514f0dc5952abb788caab3603518 @x0))
           ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Bytes.fsti(159,71-159,96)
           (= @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(159,84-159,93)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Bytes.fsti(159,84-159,93)
              (= (FStar.UInt32.v @x3) @x1)
              ;; def=FStar.Bytes.fsti(154,5-159,96); use=FStar.Bytes.fsti(159,71-159,96)
              (= (FStar.UInt32.uint_to_t @x1) @x3))
             ;; def=FStar.Bytes.fsti(154,11-154,30); use=FStar.Bytes.fsti(159,79-159,96)
             (or
              label_2
              ;; def=FStar.Bytes.fsti(154,11-154,30); use=FStar.Bytes.fsti(159,79-159,96)
              (<=
               (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt32.uint_to_t @x1)))
               (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))))))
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

; QUERY ID: (FStar.Bytes.split_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (k: Prims.nat). (* - Could not prove post-condition *) 8 * k >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_in_k_bytes’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(162,56-162,63)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(162,56-162,63)
       (>= (BoxInt_proj_0 (Prims.op_Star (BoxInt 8) @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Bytes.fits_in_k_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (k: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) k > 0 ==> k >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.repr_bytes’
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
   ;; def=FStar.Bytes.fsti(166,0-168,31); use=FStar.Bytes.fsti(166,0-168,31)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.nat)
      ;; def=FStar.Bytes.fsti(167,6-168,31); use=FStar.Bytes.fsti(167,6-168,31)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.pos)
          ;; def=Prims.fst(645,18-645,23); use=FStar.Bytes.fsti(168,29-168,30)
          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(168,29-168,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(168,29-168,30)
          (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Bytes.repr_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Bytes.fsti(172,5-182,33); use=FStar.Bytes.fsti(172,5-172,10)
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
; Encoding query formula : forall (n: Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) k > 0 ==> k >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.lemma_repr_bytes_values’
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
   ;; def=FStar.Bytes.fsti(170,0-182,33); use=FStar.Bytes.fsti(170,0-182,33)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Bytes.fsti(172,20-181,32); use=FStar.Bytes.fsti(172,20-181,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.pos)
          ;; def=Prims.fst(645,18-645,23); use=FStar.Bytes.fsti(172,30-172,40)
          (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(168,29-168,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(172,30-172,40)
          (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Bytes.lemma_repr_bytes_values, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (b: FStar.Bytes.bytes).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type FStar.UInt.uint_t 32 *)
;   FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;   FStar.UInt32.v (FStar.Bytes.len b) >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.int_of_bytes’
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
   ;; def=FStar.Bytes.fsti(190,0-192,28); use=FStar.Bytes.fsti(190,0-192,28)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(192,17-192,27)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(192,17-192,27)
        (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(192,17-192,27)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(192,17-192,27)
       (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Bytes.int_of_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.bytes_of_int (Term Term) Term)
(declare-fun FStar.Bytes.fits_in_k_bytes (Term Term) Term)
(declare-fun FStar.Bytes.int_of_bytes (Term) Term)
(declare-fun FStar.Bytes.repr_bytes (Term) Term)
(declare-fun FStar.Bytes.uint_k (Term) Term)
(declare-fun Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 (Term) Term)
(declare-fun Tm_refine_4abe363fbd476f177e4aeda14fca5100 (Term) Term)
(declare-fun Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac (Term) Term)
; Equation for FStar.Bytes.fits_in_k_bytes
;;; Fact-ids: Name FStar.Bytes.fits_in_k_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(162,4-162,19); use=FStar.Bytes.fsti(162,4-162,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Bytes.fits_in_k_bytes @x0 @x1) (FStar.UInt.size @x0 (Prims.op_Star (BoxInt 8) @x1)))
    :pattern ((FStar.Bytes.fits_in_k_bytes @x0 @x1))
    :qid equation_FStar.Bytes.fits_in_k_bytes))
  :named equation_FStar.Bytes.fits_in_k_bytes))
; Equation for FStar.Bytes.uint_k
;;; Fact-ids: Name FStar.Bytes.uint_k; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(163,5-163,11); use=FStar.Bytes.fsti(163,5-163,11)
  (forall ((@x0 Term))
   (! (= (FStar.Bytes.uint_k @x0) (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x0))
    :pattern ((FStar.Bytes.uint_k @x0))
    :qid equation_FStar.Bytes.uint_k))
  :named equation_FStar.Bytes.uint_k))
; haseq for Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05
;;; Fact-ids: Name FStar.Bytes.bytes_of_int; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(196,5-196,44)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x0))))
    :qid haseqTm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
  :named haseqTm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
; haseq for Tm_refine_4abe363fbd476f177e4aeda14fca5100
;;; Fact-ids: Name FStar.Bytes.repr_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(168,5-168,31); use=FStar.Bytes.fsti(168,5-168,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x0))))
    :qid haseqTm_refine_4abe363fbd476f177e4aeda14fca5100))
  :named haseqTm_refine_4abe363fbd476f177e4aeda14fca5100))
; haseq for Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac
;;; Fact-ids: Name FStar.Bytes.uint_k; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,48); use=FStar.Bytes.fsti(163,22-163,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x0))))
    :qid haseqTm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
  :named haseqTm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
; Lemma: FStar.Bytes.lemma_repr_bytes_values
;;; Fact-ids: Name FStar.Bytes.lemma_repr_bytes_values; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 (Prims.op_LessThan @x0 (BoxInt 256))))
      (ite
       (= @lb1 (BoxBool true))
       ;; def=FStar.Bytes.fsti(173,37-173,41); use=FStar.Bytes.fsti(173,37-173,41)
       (= (FStar.Bytes.repr_bytes @x0) (BoxInt 1))
       (let ((@lb2 (Prims.op_LessThan @x0 (BoxInt 65536))))
        (ite
         (= @lb2 (BoxBool true))
         ;; def=FStar.Bytes.fsti(174,44-174,48); use=FStar.Bytes.fsti(174,44-174,48)
         (= (FStar.Bytes.repr_bytes @x0) (BoxInt 2))
         (let ((@lb3 (Prims.op_LessThan @x0 (BoxInt 16777216))))
          (ite
           (= @lb3 (BoxBool true))
           ;; def=FStar.Bytes.fsti(175,47-175,51); use=FStar.Bytes.fsti(175,47-175,51)
           (= (FStar.Bytes.repr_bytes @x0) (BoxInt 3))
           (let ((@lb4 (Prims.op_LessThan @x0 (BoxInt 4294967296))))
            (ite
             (= @lb4 (BoxBool true))
             ;; def=FStar.Bytes.fsti(176,49-176,53); use=FStar.Bytes.fsti(176,49-176,53)
             (= (FStar.Bytes.repr_bytes @x0) (BoxInt 4))
             (let ((@lb5 (Prims.op_LessThan @x0 (BoxInt 1099511627776))))
              (ite
               (= @lb5 (BoxBool true))
               ;; def=FStar.Bytes.fsti(177,52-177,56); use=FStar.Bytes.fsti(177,52-177,56)
               (= (FStar.Bytes.repr_bytes @x0) (BoxInt 5))
               (let ((@lb6 (Prims.op_LessThan @x0 (BoxInt 281474976710656))))
                (ite
                 (= @lb6 (BoxBool true))
                 ;; def=FStar.Bytes.fsti(178,54-178,58); use=FStar.Bytes.fsti(178,54-178,58)
                 (= (FStar.Bytes.repr_bytes @x0) (BoxInt 6))
                 (let ((@lb7 (Prims.op_LessThan @x0 (BoxInt 72057594037927936))))
                  (ite
                   (= @lb7 (BoxBool true))
                   ;; def=FStar.Bytes.fsti(179,56-179,60); use=FStar.Bytes.fsti(179,56-179,60)
                   (= (FStar.Bytes.repr_bytes @x0) (BoxInt 7))
                   (let ((@lb8 (Prims.op_LessThan @x0 (BoxInt 18446744073709551616))))
                    (implies
                     (= @lb8 (BoxBool true))
                     ;; def=FStar.Bytes.fsti(180,59-180,63); use=FStar.Bytes.fsti(180,59-180,63)
                     (= (FStar.Bytes.repr_bytes @x0) (BoxInt 8)))))))))))))))))))
    :pattern ((FStar.Bytes.repr_bytes @x0))
    :qid lemma_FStar.Bytes.lemma_repr_bytes_values))
  :named lemma_FStar.Bytes.lemma_repr_bytes_values))
; Lemma: FStar.Bytes.repr_bytes_size
;;; Fact-ids: Name FStar.Bytes.repr_bytes_size; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.Bytes.uint_k @x0)))
     ;; def=FStar.Bytes.fsti(187,20-187,39); use=FStar.Bytes.fsti(187,20-187,39)
     (<= (BoxInt_proj_0 (FStar.Bytes.repr_bytes @x1)) (BoxInt_proj_0 @x0)))
    :pattern ((FStar.Bytes.fits_in_k_bytes @x1 @x0))
    :qid lemma_FStar.Bytes.repr_bytes_size))
  :named lemma_FStar.Bytes.repr_bytes_size))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.bytes_of_int; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(196,5-196,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(196,11-196,28)
      (<= (BoxInt_proj_0 (FStar.Bytes.repr_bytes @x1)) (BoxInt_proj_0 @x2))
      ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(196,32-196,43)
      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x2)))
    :qid refinement_interpretation_Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
  :named refinement_interpretation_Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.repr_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(168,5-168,31); use=FStar.Bytes.fsti(168,5-168,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Bytes.fsti(168,11-168,30); use=FStar.Bytes.fsti(168,11-168,30)
      (Valid
       ;; def=FStar.Bytes.fsti(168,11-168,30); use=FStar.Bytes.fsti(168,11-168,30)
       (FStar.Bytes.fits_in_k_bytes @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x2)))
    :qid refinement_interpretation_Tm_refine_4abe363fbd476f177e4aeda14fca5100))
  :named refinement_interpretation_Tm_refine_4abe363fbd476f177e4aeda14fca5100))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.uint_k; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,48); use=FStar.Bytes.fsti(163,22-163,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(163,28-163,47)
      (Valid
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(163,28-163,47)
       (FStar.Bytes.fits_in_k_bytes @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x2)))
    :qid refinement_interpretation_Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
  :named refinement_interpretation_Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.bytes_of_int; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(196,5-196,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
  :named refinement_kinding_Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.repr_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(168,5-168,31); use=FStar.Bytes.fsti(168,5-168,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4abe363fbd476f177e4aeda14fca5100))
  :named refinement_kinding_Tm_refine_4abe363fbd476f177e4aeda14fca5100))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.uint_k; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,48); use=FStar.Bytes.fsti(163,22-163,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
  :named refinement_kinding_Tm_refine_4ed9331e58a64785d1e7c44d04bfc8ac))
; free var typing
;;; Fact-ids: Name FStar.Bytes.bytes_of_int; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(194,4-194,16); use=FStar.Bytes.fsti(194,4-194,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (Tm_refine_311b5376e689fe39b55d7cb8c8bd1a05 @x0)))
     (HasType (FStar.Bytes.bytes_of_int @x0 @x1) (FStar.Bytes.lbytes @x0)))
    :pattern ((FStar.Bytes.bytes_of_int @x0 @x1))
    :qid typing_FStar.Bytes.bytes_of_int))
  :named typing_FStar.Bytes.bytes_of_int))
; free var typing
;;; Fact-ids: Name FStar.Bytes.fits_in_k_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(162,4-162,19); use=FStar.Bytes.fsti(162,4-162,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     (HasType (FStar.Bytes.fits_in_k_bytes @x0 @x1) Prims.prop))
    :pattern ((FStar.Bytes.fits_in_k_bytes @x0 @x1))
    :qid typing_FStar.Bytes.fits_in_k_bytes))
  :named typing_FStar.Bytes.fits_in_k_bytes))
; free var typing
;;; Fact-ids: Name FStar.Bytes.int_of_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(190,4-190,16); use=FStar.Bytes.fsti(190,4-190,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Bytes.bytes Dummy_value))
     (HasType
      (FStar.Bytes.int_of_bytes @x0)
      (FStar.Bytes.uint_k (FStar.UInt32.v (FStar.Bytes.len @x0)))))
    :pattern ((FStar.Bytes.int_of_bytes @x0))
    :qid typing_FStar.Bytes.int_of_bytes))
  :named typing_FStar.Bytes.int_of_bytes))
; free var typing
;;; Fact-ids: Name FStar.Bytes.repr_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(166,4-166,14); use=FStar.Bytes.fsti(166,4-166,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (FStar.Bytes.repr_bytes @x0) (Tm_refine_4abe363fbd476f177e4aeda14fca5100 @x0)))
    :pattern ((FStar.Bytes.repr_bytes @x0))
    :qid typing_FStar.Bytes.repr_bytes))
  :named typing_FStar.Bytes.repr_bytes))
; free var typing
;;; Fact-ids: Name FStar.Bytes.uint_k; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(163,5-163,11); use=FStar.Bytes.fsti(163,5-163,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.Bytes.uint_k @x0) (Tm_type U_zero)))
    :pattern ((FStar.Bytes.uint_k @x0))
    :qid typing_FStar.Bytes.uint_k))
  :named typing_FStar.Bytes.uint_k))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_16113b670c3948241b38ee17f4d8fb91 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_16113b670c3948241b38ee17f4d8fb91 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(200,2-200,17); use=FStar.Bytes.fsti(200,2-200,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_16113b670c3948241b38ee17f4d8fb91)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(200,9-200,16); use=FStar.Bytes.fsti(200,9-200,16)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_16113b670c3948241b38ee17f4d8fb91))
    :qid refinement_interpretation_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
  :named refinement_interpretation_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
; haseq for Tm_refine_16113b670c3948241b38ee17f4d8fb91
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_16113b670c3948241b38ee17f4d8fb91))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_16113b670c3948241b38ee17f4d8fb91))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(202,5-203,37); use=FStar.Bytes.fsti(202,5-202,10)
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
(declare-fun Tm_refine_7bda0374f43b9f41e43720326ef47c15 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,47); use=FStar.Bytes.fsti(202,20-202,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bda0374f43b9f41e43720326ef47c15))
  :named refinement_kinding_Tm_refine_7bda0374f43b9f41e43720326ef47c15))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,47); use=FStar.Bytes.fsti(202,20-202,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
      (or
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
       (Valid
        ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
        (FStar.Bytes.fits_in_k_bytes
         @x1
         (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x2 @x3)))))
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
       (Valid
        ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
        (FStar.Bytes.fits_in_k_bytes @x1 @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7bda0374f43b9f41e43720326ef47c15))
  :named refinement_interpretation_Tm_refine_7bda0374f43b9f41e43720326ef47c15))
; haseq for Tm_refine_7bda0374f43b9f41e43720326ef47c15
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,22-163,47); use=FStar.Bytes.fsti(202,20-202,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1))))
    :qid haseqTm_refine_7bda0374f43b9f41e43720326ef47c15))
  :named haseqTm_refine_7bda0374f43b9f41e43720326ef47c15))

; Encoding query formula : forall (k: Prims.nat{k <= 32}) (n: FStar.Bytes.uint_k k) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (forall (n: Prims.nat).
;       (FStar.Bytes.fits_in_k_bytes n k ==> FStar.Bytes.repr_bytes n <= k /\ k < Prims.pow2 32) /\
;       (forall (any_result: FStar.Bytes.uint_k k).
;           n == any_result ==>
;           (forall (any_result: FStar.Bytes.lbytes k).
;               FStar.Bytes.bytes_of_int k n == any_result ==>
;               (forall (return_val: FStar.Bytes.lbytes k).
;                   return_val == FStar.Bytes.bytes_of_int k n ==>
;                   FStar.Bytes.bytes_of_int k n == return_val ==>
;                   (forall (any_result: FStar.UInt.uint_t 32).
;                       FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n)) == any_result ==>
;                       FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n
;                                 )))
;                         32 ==>
;                       FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n)) >= 0))))) /\
;   (forall (any_result: Type0).
;       n:
;       Prims.nat
;         { FStar.Bytes.fits_in_k_bytes n
;             (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n))) \/
;           FStar.Bytes.fits_in_k_bytes n k } ==
;       any_result ==>
;       (FStar.Bytes.fits_in_k_bytes n k ==> FStar.Bytes.repr_bytes n <= k /\ k < Prims.pow2 32) /\
;       (forall (any_result: FStar.Bytes.uint_k k).
;           n == any_result ==>
;           (forall (any_result: FStar.Bytes.lbytes k).
;               FStar.Bytes.bytes_of_int k n == any_result ==>
;               (forall (return_val: FStar.Bytes.lbytes k).
;                   return_val == FStar.Bytes.bytes_of_int k n ==>
;                   FStar.Bytes.bytes_of_int k n == return_val ==>
;                   (forall (any_result:
;                       FStar.Bytes.uint_k (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k
;                                     n)))).
;                       FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int k n) == any_result ==>
;                       (FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int
;                                   k
;                                   n))
;                           (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n))) ==>
;                         FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int
;                                   k
;                                   n))
;                           (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n))) \/
;                         FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int
;                                   k
;                                   n))
;                           k) /\
;                       (forall (return_val:
;                           n:
;                           Prims.nat
;                             { FStar.Bytes.fits_in_k_bytes n
;                                 (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n))) \/
;                               FStar.Bytes.fits_in_k_bytes n k }).
;                           return_val == FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int k n) ==>
;                           FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int k n) == return_val ==>
;                           FStar.Bytes.fits_in_k_bytes n k ==>
;                           FStar.Bytes.fits_in_k_bytes n
;                             (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int k n))) \/
;                           FStar.Bytes.fits_in_k_bytes n k))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.int_of_bytes_of_int’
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
   ;; def=FStar.Bytes.fsti(199,0-203,37); use=FStar.Bytes.fsti(199,0-203,37)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_16113b670c3948241b38ee17f4d8fb91)
       (HasType @x1 (FStar.Bytes.uint_k @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(202,20-202,58)
      (and
       ;; def=FStar.Bytes.fsti(202,20-202,58); use=FStar.Bytes.fsti(202,20-202,58)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Prims.nat)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(202,20-202,58)
          (and
           (implies
            ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
            (Valid
             ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,20-202,58)
             (FStar.Bytes.fits_in_k_bytes @x1 @x0))
            ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(202,20-202,58)
            (and
             ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(202,50-202,51)
             (or
              label_1
              ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(202,20-202,58)
              (<= (BoxInt_proj_0 (FStar.Bytes.repr_bytes @x1)) (BoxInt_proj_0 @x0)))
             ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(202,50-202,51)
             (or
              label_2
              ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(202,20-202,58)
              (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.Bytes.uint_k @x0))
               ;; def=FStar.Bytes.fsti(196,5-201,6); use=FStar.Bytes.fsti(202,20-202,58)
               (= @x1 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.Bytes.lbytes @x0))
                  ;; def=FStar.Bytes.fsti(197,5-202,52); use=FStar.Bytes.fsti(202,20-202,58)
                  (= (FStar.Bytes.bytes_of_int @x0 @x1) @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(202,20-202,58)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.Bytes.lbytes @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(202,20-202,58)
                     (= @x6 (FStar.Bytes.bytes_of_int @x0 @x1))
                     ;; def=FStar.Bytes.fsti(49,18-202,52); use=FStar.Bytes.fsti(202,20-202,58)
                     (= (FStar.Bytes.bytes_of_int @x0 @x1) @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.UInt.uint_t (BoxInt 32)))
                        ;; def=FStar.Bytes.fsti(162,31-192,27); use=FStar.Bytes.fsti(202,20-202,58)
                        (= (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1))) @x7)
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(202,20-202,58)
                        (Valid
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(202,20-202,58)
                         (FStar.UInt.size
                          (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1)))
                          (BoxInt 32))))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(202,21-202,33)
                       (or
                        label_3
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(202,20-202,58)
                        (>=
                         (BoxInt_proj_0
                          (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1))))
                         (BoxInt_proj_0 (BoxInt 0)))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_type U_zero))
           ;; def=Prims.fst(160,31-160,32); use=FStar.Bytes.fsti(202,20-202,58)
           (= (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1) @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(202,20-202,58)
          (and
           (implies
            ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,50-202,51)
            (Valid
             ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,50-202,51)
             (FStar.Bytes.fits_in_k_bytes @x1 @x0))
            ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(202,50-202,51)
            (and
             ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(202,50-202,51)
             (or
              label_4
              ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(202,50-202,51)
              (<= (BoxInt_proj_0 (FStar.Bytes.repr_bytes @x1)) (BoxInt_proj_0 @x0)))
             ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(202,50-202,51)
             (or
              label_5
              ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(202,50-202,51)
              (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.Bytes.uint_k @x0))
               ;; def=FStar.Bytes.fsti(196,5-201,6); use=FStar.Bytes.fsti(202,20-202,58)
               (= @x1 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.Bytes.lbytes @x0))
                  ;; def=FStar.Bytes.fsti(197,5-202,52); use=FStar.Bytes.fsti(202,34-202,52)
                  (= (FStar.Bytes.bytes_of_int @x0 @x1) @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(202,20-202,58)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.Bytes.lbytes @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(202,20-202,58)
                     (= @x6 (FStar.Bytes.bytes_of_int @x0 @x1))
                     ;; def=FStar.Bytes.fsti(191,4-202,52); use=FStar.Bytes.fsti(202,20-202,58)
                     (= (FStar.Bytes.bytes_of_int @x0 @x1) @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(202,20-202,58)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (FStar.Bytes.uint_k
                          (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1)))))
                        ;; def=FStar.Bytes.fsti(163,22-202,52); use=FStar.Bytes.fsti(202,20-202,58)
                        (= (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1)) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(202,20-202,58)
                       (and
                        (implies
                         ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                         (Valid
                          ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                          (FStar.Bytes.fits_in_k_bytes
                           (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1))
                           (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1)))))
                         ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                         (or
                          label_6
                          ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                          (Valid
                           ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                           (FStar.Bytes.fits_in_k_bytes
                            (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1))
                            (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1)))))
                          ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                          (Valid
                           ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,21-202,52)
                           (FStar.Bytes.fits_in_k_bytes
                            (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1))
                            @x0))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(202,20-202,58)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (Tm_refine_7bda0374f43b9f41e43720326ef47c15 @x0 @x1))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(202,20-202,58)
                            (= @x8 (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1)))
                            ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(202,20-202,58)
                            (= (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1)) @x8)
                            ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                            (Valid
                             ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                             (FStar.Bytes.fits_in_k_bytes @x1 @x0)))
                           ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                           (or
                            label_7
                            ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                            (Valid
                             ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                             (FStar.Bytes.fits_in_k_bytes
                              @x1
                              (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int @x0 @x1)))))
                            ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                            (Valid
                             ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(202,56-202,57)
                             (FStar.Bytes.fits_in_k_bytes @x1 @x0))))
                          :qid @query.11))))
                      :qid @query.10)))
                   :qid @query.9)))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.6))))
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

; QUERY ID: (FStar.Bytes.int_of_bytes_of_int, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_16113b670c3948241b38ee17f4d8fb91 () Term)
(declare-fun Tm_refine_924bb3e83dc57a3f506ccaedb3e29376 () Term)
; haseq for Tm_refine_16113b670c3948241b38ee17f4d8fb91
;;; Fact-ids: Name FStar.Bytes.int_of_bytes_of_int; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_16113b670c3948241b38ee17f4d8fb91))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_16113b670c3948241b38ee17f4d8fb91))
; haseq for Tm_refine_924bb3e83dc57a3f506ccaedb3e29376
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_924bb3e83dc57a3f506ccaedb3e29376))
; Lemma: FStar.Bytes.int_of_bytes_of_int
;;; Fact-ids: Name FStar.Bytes.int_of_bytes_of_int; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_16113b670c3948241b38ee17f4d8fb91)
      (HasType @x1 (FStar.Bytes.uint_k @x0)))
     ;; def=FStar.Bytes.fsti(202,20-202,58); use=FStar.Bytes.fsti(202,20-202,58)
     (= (FStar.Bytes.int_of_bytes (FStar.Bytes.bytes_of_int @x0 @x1)) @x1))
    :pattern ((FStar.Bytes.bytes_of_int @x0 @x1))
    :qid lemma_FStar.Bytes.int_of_bytes_of_int))
  :named lemma_FStar.Bytes.int_of_bytes_of_int))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.int_of_bytes_of_int; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(200,2-200,17); use=FStar.Bytes.fsti(200,2-200,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_16113b670c3948241b38ee17f4d8fb91)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(200,9-200,16); use=FStar.Bytes.fsti(200,9-200,16)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_16113b670c3948241b38ee17f4d8fb91))
    :qid refinement_interpretation_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
  :named refinement_interpretation_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
    :qid refinement_interpretation_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
  :named refinement_interpretation_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.int_of_bytes_of_int; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_16113b670c3948241b38ee17f4d8fb91 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_16113b670c3948241b38ee17f4d8fb91))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.lbytes; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_924bb3e83dc57a3f506ccaedb3e29376 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_924bb3e83dc57a3f506ccaedb3e29376))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(206,4-206,27); use=FStar.Bytes.fsti(206,4-206,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(206,12-206,26); use=FStar.Bytes.fsti(206,12-206,26)
      (<= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
    :qid refinement_interpretation_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
  :named refinement_interpretation_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
; haseq for Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
   (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
  :named haseqTm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(207,5-208,35); use=FStar.Bytes.fsti(207,5-207,10)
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

(declare-fun Tm_refine_848e4183ba2a18d342e87c6e8d878c6d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(207,21-207,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_848e4183ba2a18d342e87c6e8d878c6d))
  :named refinement_kinding_Tm_refine_848e4183ba2a18d342e87c6e8d878c6d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(207,21-207,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(207,21-207,33)
      (<=
       (BoxInt_proj_0 (FStar.Bytes.repr_bytes @x1))
       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))))
      ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(207,21-207,33)
      (<
       (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2)))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x2)))
    :qid refinement_interpretation_Tm_refine_848e4183ba2a18d342e87c6e8d878c6d))
  :named refinement_interpretation_Tm_refine_848e4183ba2a18d342e87c6e8d878c6d))
; haseq for Tm_refine_848e4183ba2a18d342e87c6e8d878c6d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(196,5-196,44); use=FStar.Bytes.fsti(207,21-207,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x0))))
    :qid haseqTm_refine_848e4183ba2a18d342e87c6e8d878c6d))
  :named haseqTm_refine_848e4183ba2a18d342e87c6e8d878c6d))



(declare-fun Tm_refine_83569f02be1205ee255cf697641aa49a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-206,26); use=FStar.Bytes.fsti(207,20-207,67)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_83569f02be1205ee255cf697641aa49a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83569f02be1205ee255cf697641aa49a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83569f02be1205ee255cf697641aa49a))
  :named refinement_kinding_Tm_refine_83569f02be1205ee255cf697641aa49a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-206,26); use=FStar.Bytes.fsti(207,20-207,67)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83569f02be1205ee255cf697641aa49a @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(76,30-206,26); use=FStar.Bytes.fsti(207,20-207,67)
      (or
       ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(207,20-207,67)
       (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (FStar.UInt32.v (FStar.Bytes.len @x2)))
       ;; def=FStar.Bytes.fsti(206,12-206,26); use=FStar.Bytes.fsti(207,65-207,66)
       (<= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83569f02be1205ee255cf697641aa49a @x2)))
    :qid refinement_interpretation_Tm_refine_83569f02be1205ee255cf697641aa49a))
  :named refinement_interpretation_Tm_refine_83569f02be1205ee255cf697641aa49a))
; haseq for Tm_refine_83569f02be1205ee255cf697641aa49a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,22-206,26); use=FStar.Bytes.fsti(207,20-207,67)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83569f02be1205ee255cf697641aa49a @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83569f02be1205ee255cf697641aa49a @x0))))
    :qid haseqTm_refine_83569f02be1205ee255cf697641aa49a))
  :named haseqTm_refine_83569f02be1205ee255cf697641aa49a))
; Encoding query formula : forall (b: FStar.Bytes.bytes{FStar.UInt32.v (FStar.Bytes.len b) <= 32})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (forall (b: FStar.Bytes.bytes).
;       (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;         FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 \/
;         FStar.UInt32.v (FStar.Bytes.len b) >= 0) /\
;       (forall (return_val: x: Prims.int{FStar.UInt.size x 32 \/ x >= 0}).
;           return_val == FStar.UInt32.v (FStar.Bytes.len b) ==>
;           FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;           FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 \/
;           FStar.UInt32.v (FStar.Bytes.len b) >= 0)) /\
;   (forall (any_result: Type0).
;       b:
;       FStar.Bytes.bytes
;         { FStar.UInt32.v (FStar.Bytes.len b) = FStar.UInt32.v (FStar.Bytes.len b) \/
;           FStar.UInt32.v (FStar.Bytes.len b) <= 32 } ==
;       any_result ==>
;       (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;         FStar.UInt32.v (FStar.Bytes.len b) >= 0) /\
;       (forall (return_val: Prims.nat).
;           return_val == FStar.UInt32.v (FStar.Bytes.len b) ==>
;           (FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b)) ==>
;             FStar.Bytes.repr_bytes (FStar.Bytes.int_of_bytes b) <=
;             FStar.UInt32.v (FStar.Bytes.len b) /\ FStar.UInt32.v (FStar.Bytes.len b) < Prims.pow2 32
;           ) /\
;           (forall (return_val:
;               n:
;               Prims.nat
;                 { FStar.Bytes.repr_bytes n <= FStar.UInt32.v (FStar.Bytes.len b) /\
;                   FStar.UInt32.v (FStar.Bytes.len b) < Prims.pow2 32 }).
;               return_val == FStar.Bytes.int_of_bytes b ==>
;               (forall (any_result: FStar.Bytes.lbytes (FStar.UInt32.v (FStar.Bytes.len b))).
;                   FStar.Bytes.bytes_of_int (FStar.UInt32.v (FStar.Bytes.len b))
;                     (FStar.Bytes.int_of_bytes b) ==
;                   any_result ==>
;                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int (FStar.UInt32.v (FStar.Bytes.len
;                                     b))
;                             (FStar.Bytes.int_of_bytes b))) =
;                   FStar.UInt32.v (FStar.Bytes.len b) ==>
;                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int (FStar.UInt32.v (FStar.Bytes.len
;                                     b))
;                             (FStar.Bytes.int_of_bytes b))) =
;                   FStar.UInt32.v (FStar.Bytes.len b) \/
;                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.bytes_of_int (FStar.UInt32.v (FStar.Bytes.len
;                                     b))
;                             (FStar.Bytes.int_of_bytes b))) <=
;                   32))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.bytes_of_int_of_bytes’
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
   ;; def=FStar.Bytes.fsti(205,0-208,35); use=FStar.Bytes.fsti(205,0-208,35)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6)
       (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(207,20-207,67)
      (and
       ;; def=FStar.Bytes.fsti(207,20-207,67); use=FStar.Bytes.fsti(207,20-207,67)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.Bytes.bytes Dummy_value))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(207,20-207,67)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
             (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x2)) (BoxInt 32)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,30-76,38)
            (or
             label_1
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
              (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x2)) (BoxInt 32)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(207,20-207,67)
             (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(207,20-207,67)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(207,20-207,67)
               (= @x3 (FStar.UInt32.v (FStar.Bytes.len @x2)))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
                (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(207,34-207,44)
              (or
               label_2
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,20-207,67)
                (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(207,20-207,67)
               (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(207,20-207,67)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type U_zero))
           ;; def=Prims.fst(160,31-160,32); use=FStar.Bytes.fsti(207,20-207,67)
           (= (Tm_refine_83569f02be1205ee255cf697641aa49a @x0) @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(207,20-207,67)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,34-207,44)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(207,34-207,44)
             (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(207,34-207,44)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(207,34-207,44)
             (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(207,20-207,67)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(207,20-207,67)
               (= @x3 (FStar.UInt32.v (FStar.Bytes.len @x0))))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(207,20-207,67)
              (and
               (implies
                ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(207,45-207,61)
                (Valid
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(207,45-207,61)
                 (FStar.Bytes.fits_in_k_bytes
                  (FStar.Bytes.int_of_bytes @x0)
                  (FStar.UInt32.v (FStar.Bytes.len @x0))))
                ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(207,45-207,61)
                (and
                 ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(207,45-207,61)
                 (or
                  label_4
                  ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(207,45-207,61)
                  (<=
                   (BoxInt_proj_0 (FStar.Bytes.repr_bytes (FStar.Bytes.int_of_bytes @x0)))
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
                 ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(207,45-207,61)
                 (or
                  label_5
                  ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(207,45-207,61)
                  (<
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))
                   (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(207,20-207,67)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_refine_848e4183ba2a18d342e87c6e8d878c6d @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(207,20-207,67)
                   (= @x4 (FStar.Bytes.int_of_bytes @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(207,20-207,67)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (FStar.Bytes.lbytes (FStar.UInt32.v (FStar.Bytes.len @x0))))
                      ;; def=FStar.Bytes.fsti(76,22-207,61); use=FStar.Bytes.fsti(207,20-207,67)
                      (=
                       (FStar.Bytes.bytes_of_int
                        (FStar.UInt32.v (FStar.Bytes.len @x0))
                        (FStar.Bytes.int_of_bytes @x0))
                       @x5)
                      ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(207,21-207,61)
                      (=
                       (FStar.UInt32.v
                        (FStar.Bytes.len
                         (FStar.Bytes.bytes_of_int
                          (FStar.UInt32.v (FStar.Bytes.len @x0))
                          (FStar.Bytes.int_of_bytes @x0))))
                       (FStar.UInt32.v (FStar.Bytes.len @x0))))
                     ;; def=FStar.Bytes.fsti(76,30-206,26); use=FStar.Bytes.fsti(207,21-207,61)
                     (or
                      label_6
                      ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(207,21-207,61)
                      (=
                       (FStar.UInt32.v
                        (FStar.Bytes.len
                         (FStar.Bytes.bytes_of_int
                          (FStar.UInt32.v (FStar.Bytes.len @x0))
                          (FStar.Bytes.int_of_bytes @x0))))
                       (FStar.UInt32.v (FStar.Bytes.len @x0)))
                      ;; def=FStar.Bytes.fsti(206,12-206,26); use=FStar.Bytes.fsti(207,21-207,61)
                      (<=
                       (BoxInt_proj_0
                        (FStar.UInt32.v
                         (FStar.Bytes.len
                          (FStar.Bytes.bytes_of_int
                           (FStar.UInt32.v (FStar.Bytes.len @x0))
                           (FStar.Bytes.int_of_bytes @x0)))))
                       (BoxInt_proj_0 (BoxInt 32)))))
                    :qid @query.6)))
                 :qid @query.5))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bytes.bytes_of_int_of_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6 () Term)
; haseq for Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6
;;; Fact-ids: Name FStar.Bytes.bytes_of_int_of_bytes; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
   (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
  :named haseqTm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
; Lemma: FStar.Bytes.bytes_of_int_of_bytes
;;; Fact-ids: Name FStar.Bytes.bytes_of_int_of_bytes; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6)
     ;; def=FStar.Bytes.fsti(207,20-207,67); use=FStar.Bytes.fsti(207,20-207,67)
     (=
      (FStar.Bytes.bytes_of_int
       (FStar.UInt32.v (FStar.Bytes.len @x0))
       (FStar.Bytes.int_of_bytes @x0))
      @x0))
    :pattern ((FStar.Bytes.int_of_bytes @x0))
    :qid lemma_FStar.Bytes.bytes_of_int_of_bytes))
  :named lemma_FStar.Bytes.bytes_of_int_of_bytes))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.bytes_of_int_of_bytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(206,4-206,27); use=FStar.Bytes.fsti(206,4-206,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(206,12-206,26); use=FStar.Bytes.fsti(206,12-206,26)
      (<= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
    :qid refinement_interpretation_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
  :named refinement_interpretation_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.bytes_of_int_of_bytes; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1a10f77b983c08957e6e3d67f89d5b6))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e105a4dc5034f86e85960084c0ef4e99 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_e105a4dc5034f86e85960084c0ef4e99 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e105a4dc5034f86e85960084c0ef4e99))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(212,4-212,26); use=FStar.Bytes.fsti(212,4-212,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e105a4dc5034f86e85960084c0ef4e99)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(212,12-212,25); use=FStar.Bytes.fsti(212,12-212,25)
      (<= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 4)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e105a4dc5034f86e85960084c0ef4e99))
    :qid refinement_interpretation_Tm_refine_e105a4dc5034f86e85960084c0ef4e99))
  :named refinement_interpretation_Tm_refine_e105a4dc5034f86e85960084c0ef4e99))
; haseq for Tm_refine_e105a4dc5034f86e85960084c0ef4e99
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e105a4dc5034f86e85960084c0ef4e99))
   (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
  :named haseqTm_refine_e105a4dc5034f86e85960084c0ef4e99))
(declare-fun Tm_refine_55b357d0249998888286a54bc40f0d43 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55b357d0249998888286a54bc40f0d43))
  :named refinement_kinding_Tm_refine_55b357d0249998888286a54bc40f0d43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55b357d0249998888286a54bc40f0d43 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,5-213,37)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,5-213,37)
        (FStar.UInt.size @x1 (BoxInt 32)))
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,5-213,37)
        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
        (Valid
         ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
         (FStar.Bytes.fits_in_k_bytes @x1 (FStar.UInt32.v (FStar.Bytes.len @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55b357d0249998888286a54bc40f0d43 @x2)))
    :qid refinement_interpretation_Tm_refine_55b357d0249998888286a54bc40f0d43))
  :named refinement_interpretation_Tm_refine_55b357d0249998888286a54bc40f0d43))
; haseq for Tm_refine_55b357d0249998888286a54bc40f0d43
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0))))
    :qid haseqTm_refine_55b357d0249998888286a54bc40f0d43))
  :named haseqTm_refine_55b357d0249998888286a54bc40f0d43))

; Encoding query formula : forall (b: FStar.Bytes.bytes{FStar.UInt32.v (FStar.Bytes.len b) <= 4}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (n: FStar.UInt32.t).
;     (forall (x: Prims.int).
;         ~(FStar.UInt.size x 32) ==>
;         x >= 0 ==>
;         x >= 0 /\
;         (forall (any_result: Prims.int).
;             x == any_result ==>
;             FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;             FStar.UInt32.v (FStar.Bytes.len b) >= 0)) /\
;     (forall (any_result: Type0).
;         x:
;         Prims.int
;           { FStar.UInt.size x 32 \/
;             x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) } ==
;         any_result ==>
;         (FStar.UInt.size (FStar.UInt32.v n) 32 ==>
;           FStar.UInt.size (FStar.UInt32.v n) 32 \/
;           FStar.UInt32.v n >= 0 /\
;           FStar.Bytes.fits_in_k_bytes (FStar.UInt32.v n) (FStar.UInt32.v (FStar.Bytes.len b))) /\
;         (forall (return_val:
;             x:
;             Prims.int
;               { FStar.UInt.size x 32 \/
;                 x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) }).
;             return_val == FStar.UInt32.v n ==>
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b)) ==>
;             FStar.UInt.size (FStar.Bytes.int_of_bytes b) 32 \/
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.int32_of_bytes’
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
   ;; def=FStar.Bytes.fsti(211,0-213,37); use=FStar.Bytes.fsti(211,0-213,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_e105a4dc5034f86e85960084c0ef4e99)
      ;; def=FStar.Bytes.fsti(212,4-213,37); use=FStar.Bytes.fsti(212,4-213,37)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(213,5-213,37)
         (and
          ;; def=FStar.Bytes.fsti(213,5-213,37); use=FStar.Bytes.fsti(213,5-213,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,34)
              (not
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,34)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,34)
                (FStar.UInt.size @x2 (BoxInt 32))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,34)
              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(213,22-213,34)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(163,44-163,45)
              (or
               label_1
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,34)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(213,22-213,34)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.int)
                  ;; def=FStar.Bytes.fsti(162,21-162,22); use=FStar.Bytes.fsti(213,22-213,34)
                  (= @x2 @x3)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,34)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,34)
                   (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,34)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,34)
                  (>=
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))
                   (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3))))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(213,5-213,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.Bytes.fsti(213,5-213,37)
              (= (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(213,5-213,37)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,11-213,18)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,11-213,18)
                (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
               ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,11-213,18)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,11-213,18)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,11-213,18)
                 (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
                ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,11-213,18)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,11-213,18)
                 (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,11-213,18)
                 (Valid
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,11-213,18)
                  (FStar.Bytes.fits_in_k_bytes
                   (FStar.UInt32.v @x1)
                   (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(213,5-213,37)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Tm_refine_55b357d0249998888286a54bc40f0d43 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(213,5-213,37)
                  (= @x3 (FStar.UInt32.v @x1))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,36)
                  (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,36)
                  (Valid
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,36)
                   (FStar.Bytes.fits_in_k_bytes
                    (FStar.Bytes.int_of_bytes @x0)
                    (FStar.UInt32.v (FStar.Bytes.len @x0)))))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
                 (or
                  label_4
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,36)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(213,22-213,36)
                   (FStar.UInt.size (FStar.Bytes.int_of_bytes @x0) (BoxInt 32)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(213,22-213,36)
                   (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
                   (Valid
                    ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(213,22-213,34)
                    (FStar.Bytes.fits_in_k_bytes
                     (FStar.Bytes.int_of_bytes @x0)
                     (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
                :qid @query.5))))
            :qid @query.4))))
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

; QUERY ID: (FStar.Bytes.int32_of_bytes, 1)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_adf158a3b09982f079824e86665bd1e6 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_adf158a3b09982f079824e86665bd1e6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_adf158a3b09982f079824e86665bd1e6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(216,4-216,26); use=FStar.Bytes.fsti(216,4-216,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_adf158a3b09982f079824e86665bd1e6)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(216,12-216,25); use=FStar.Bytes.fsti(216,12-216,25)
      (<= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 (BoxInt 2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_adf158a3b09982f079824e86665bd1e6))
    :qid refinement_interpretation_Tm_refine_adf158a3b09982f079824e86665bd1e6))
  :named refinement_interpretation_Tm_refine_adf158a3b09982f079824e86665bd1e6))
; haseq for Tm_refine_adf158a3b09982f079824e86665bd1e6
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_adf158a3b09982f079824e86665bd1e6))
   (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
  :named haseqTm_refine_adf158a3b09982f079824e86665bd1e6))
(declare-fun Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08))
  :named refinement_kinding_Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,5-217,37)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,5-217,37)
        (FStar.UInt.size @x1 (BoxInt 16)))
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,5-217,37)
        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
        (Valid
         ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
         (FStar.Bytes.fits_in_k_bytes @x1 (FStar.UInt32.v (FStar.Bytes.len @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x2)))
    :qid refinement_interpretation_Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08))
  :named refinement_interpretation_Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08))
; haseq for Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0))))
    :qid haseqTm_refine_4a58ebbda1ee07a12d3bc8500de68f08))
  :named haseqTm_refine_4a58ebbda1ee07a12d3bc8500de68f08))

; Encoding query formula : forall (b: FStar.Bytes.bytes{FStar.UInt32.v (FStar.Bytes.len b) <= 2}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (n: FStar.UInt16.t).
;     (forall (x: Prims.int).
;         ~(FStar.UInt.size x 16) ==>
;         x >= 0 ==>
;         x >= 0 /\
;         (forall (any_result: Prims.int).
;             x == any_result ==>
;             FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;             FStar.UInt32.v (FStar.Bytes.len b) >= 0)) /\
;     (forall (any_result: Type0).
;         x:
;         Prims.int
;           { FStar.UInt.size x 16 \/
;             x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) } ==
;         any_result ==>
;         (FStar.UInt.size (FStar.UInt16.v n) 16 ==>
;           FStar.UInt.size (FStar.UInt16.v n) 16 \/
;           FStar.UInt16.v n >= 0 /\
;           FStar.Bytes.fits_in_k_bytes (FStar.UInt16.v n) (FStar.UInt32.v (FStar.Bytes.len b))) /\
;         (forall (return_val:
;             x:
;             Prims.int
;               { FStar.UInt.size x 16 \/
;                 x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) }).
;             return_val == FStar.UInt16.v n ==>
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b)) ==>
;             FStar.UInt.size (FStar.Bytes.int_of_bytes b) 16 \/
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.int16_of_bytes’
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
   ;; def=FStar.Bytes.fsti(215,0-217,37); use=FStar.Bytes.fsti(215,0-217,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_adf158a3b09982f079824e86665bd1e6)
      ;; def=FStar.Bytes.fsti(216,4-217,37); use=FStar.Bytes.fsti(216,4-217,37)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt16.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(217,5-217,37)
         (and
          ;; def=FStar.Bytes.fsti(217,5-217,37); use=FStar.Bytes.fsti(217,5-217,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,34)
              (not
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,34)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,34)
                (FStar.UInt.size @x2 (BoxInt 16))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,34)
              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(217,22-217,34)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(163,44-163,45)
              (or
               label_1
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,34)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(217,22-217,34)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.int)
                  ;; def=FStar.Bytes.fsti(162,21-162,22); use=FStar.Bytes.fsti(217,22-217,34)
                  (= @x2 @x3)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,34)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,34)
                   (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,34)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,34)
                  (>=
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))
                   (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3))))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(217,5-217,37)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.Bytes.fsti(217,5-217,37)
              (= (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(217,5-217,37)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,11-217,18)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,11-217,18)
                (FStar.UInt.size (FStar.UInt16.v @x1) (BoxInt 16)))
               ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,11-217,18)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,11-217,18)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,11-217,18)
                 (FStar.UInt.size (FStar.UInt16.v @x1) (BoxInt 16)))
                ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,11-217,18)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,11-217,18)
                 (>= (BoxInt_proj_0 (FStar.UInt16.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,11-217,18)
                 (Valid
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,11-217,18)
                  (FStar.Bytes.fits_in_k_bytes
                   (FStar.UInt16.v @x1)
                   (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(217,5-217,37)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Tm_refine_4a58ebbda1ee07a12d3bc8500de68f08 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(217,5-217,37)
                  (= @x3 (FStar.UInt16.v @x1))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,36)
                  (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,36)
                  (Valid
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,36)
                   (FStar.Bytes.fits_in_k_bytes
                    (FStar.Bytes.int_of_bytes @x0)
                    (FStar.UInt32.v (FStar.Bytes.len @x0)))))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
                 (or
                  label_4
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,36)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(217,22-217,36)
                   (FStar.UInt.size (FStar.Bytes.int_of_bytes @x0) (BoxInt 16)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(217,22-217,36)
                   (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
                   (Valid
                    ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(217,22-217,34)
                    (FStar.Bytes.fits_in_k_bytes
                     (FStar.Bytes.int_of_bytes @x0)
                     (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
                :qid @query.5))))
            :qid @query.4))))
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

; QUERY ID: (FStar.Bytes.int16_of_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt8.uint_to_t (Term) Term)
(declare-fun FStar.UInt8.v (Term) Term)
(declare-fun Tm_refine_25c72d704900d626b30894312c325451 (Term) Term)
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
; refinement kinding
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
  :named refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(220,4-220,25); use=FStar.Bytes.fsti(220,4-220,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(220,12-220,24); use=FStar.Bytes.fsti(220,12-220,24)
      (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
    :qid refinement_interpretation_Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
  :named refinement_interpretation_Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
; haseq for Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
   (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
  :named haseqTm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea))
(declare-fun Tm_refine_9375a2f4d878a43f5c0597227194ba20 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9375a2f4d878a43f5c0597227194ba20))
  :named refinement_kinding_Tm_refine_9375a2f4d878a43f5c0597227194ba20))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,5-221,34)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,5-221,34)
        (FStar.UInt.size @x1 (BoxInt 8)))
       ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,5-221,34)
        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
        (Valid
         ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
         (FStar.Bytes.fits_in_k_bytes @x1 (FStar.UInt32.v (FStar.Bytes.len @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x2)))
    :qid refinement_interpretation_Tm_refine_9375a2f4d878a43f5c0597227194ba20))
  :named refinement_interpretation_Tm_refine_9375a2f4d878a43f5c0597227194ba20))
; haseq for Tm_refine_9375a2f4d878a43f5c0597227194ba20
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0))))
    :qid haseqTm_refine_9375a2f4d878a43f5c0597227194ba20))
  :named haseqTm_refine_9375a2f4d878a43f5c0597227194ba20))

; Encoding query formula : forall (b: FStar.Bytes.bytes{FStar.UInt32.v (FStar.Bytes.len b) = 1}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (n: FStar.UInt8.t).
;     (forall (x: Prims.int).
;         ~(FStar.UInt.size x 8) ==>
;         x >= 0 ==>
;         x >= 0 /\
;         (forall (any_result: Prims.int).
;             x == any_result ==>
;             FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;             FStar.UInt32.v (FStar.Bytes.len b) >= 0)) /\
;     (forall (any_result: Type0).
;         x:
;         Prims.int
;           { FStar.UInt.size x 8 \/
;             x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) } ==
;         any_result ==>
;         (FStar.UInt.size (FStar.UInt8.v n) 8 ==>
;           FStar.UInt.size (FStar.UInt8.v n) 8 \/
;           FStar.UInt8.v n >= 0 /\
;           FStar.Bytes.fits_in_k_bytes (FStar.UInt8.v n) (FStar.UInt32.v (FStar.Bytes.len b))) /\
;         (forall (return_val:
;             x:
;             Prims.int
;               { FStar.UInt.size x 8 \/
;                 x >= 0 /\ FStar.Bytes.fits_in_k_bytes x (FStar.UInt32.v (FStar.Bytes.len b)) }).
;             return_val == FStar.UInt8.v n ==>
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b)) ==>
;             FStar.UInt.size (FStar.Bytes.int_of_bytes b) 8 \/
;             FStar.Bytes.int_of_bytes b >= 0 /\
;             FStar.Bytes.fits_in_k_bytes (FStar.Bytes.int_of_bytes b)
;               (FStar.UInt32.v (FStar.Bytes.len b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.int8_of_bytes’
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
   ;; def=FStar.Bytes.fsti(219,0-221,34); use=FStar.Bytes.fsti(219,0-221,34)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_c973f16ff13b3cfd3c24ce17b21aa2ea)
      ;; def=FStar.Bytes.fsti(220,4-221,34); use=FStar.Bytes.fsti(220,4-221,34)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt8.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(221,5-221,34)
         (and
          ;; def=FStar.Bytes.fsti(221,5-221,34); use=FStar.Bytes.fsti(221,5-221,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,31)
              (not
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,31)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,31)
                (FStar.UInt.size @x2 (BoxInt 8))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,31)
              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(221,19-221,31)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(163,44-163,45)
              (or
               label_1
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,31)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(221,19-221,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.int)
                  ;; def=FStar.Bytes.fsti(162,21-162,22); use=FStar.Bytes.fsti(221,19-221,31)
                  (= @x2 @x3)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,31)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,31)
                   (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x0)) (BoxInt 32))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,31)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,31)
                  (>=
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))
                   (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3))))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(221,5-221,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Tm_type U_zero))
              ;; def=Prims.fst(556,31-556,32); use=FStar.Bytes.fsti(221,5-221,34)
              (= (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0) @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(221,5-221,34)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,10-221,16)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,10-221,16)
                (FStar.UInt.size (FStar.UInt8.v @x1) (BoxInt 8)))
               ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,10-221,16)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,10-221,16)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,10-221,16)
                 (FStar.UInt.size (FStar.UInt8.v @x1) (BoxInt 8)))
                ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,10-221,16)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,10-221,16)
                 (>= (BoxInt_proj_0 (FStar.UInt8.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,10-221,16)
                 (Valid
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,10-221,16)
                  (FStar.Bytes.fits_in_k_bytes
                   (FStar.UInt8.v @x1)
                   (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(221,5-221,34)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Tm_refine_9375a2f4d878a43f5c0597227194ba20 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(221,5-221,34)
                  (= @x3 (FStar.UInt8.v @x1))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,33)
                  (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,33)
                  (Valid
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,33)
                   (FStar.Bytes.fits_in_k_bytes
                    (FStar.Bytes.int_of_bytes @x0)
                    (FStar.UInt32.v (FStar.Bytes.len @x0)))))
                 ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
                 (or
                  label_4
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,33)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(221,19-221,33)
                   (FStar.UInt.size (FStar.Bytes.int_of_bytes @x0) (BoxInt 8)))
                  ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(221,19-221,33)
                   (>= (BoxInt_proj_0 (FStar.Bytes.int_of_bytes @x0)) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
                   (Valid
                    ;; def=FStar.Bytes.fsti(163,28-163,47); use=FStar.Bytes.fsti(221,19-221,31)
                    (FStar.Bytes.fits_in_k_bytes
                     (FStar.Bytes.int_of_bytes @x0)
                     (FStar.UInt32.v (FStar.Bytes.len @x0)))))))
                :qid @query.5))))
            :qid @query.4))))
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

; QUERY ID: (FStar.Bytes.int8_of_bytes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Bytes.lbytes 4).
;     (* - Subtyping check failed\n  - Expected type n: Prims.nat{repr_bytes n <= 4 /\ 4 < Prims.pow2 32}\n    got type FStar.UInt.uint_t FStar.UInt32.n *)
;     FStar.UInt.size (FStar.UInt32.v n) 32 ==>
;     FStar.UInt32.v n >= 0 /\ (FStar.Bytes.repr_bytes (FStar.UInt32.v n) <= 4) /\ (4 < Prims.pow2 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.bytes_of_int32’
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
   ;; def=FStar.Bytes.fsti(223,0-225,46); use=FStar.Bytes.fsti(223,0-225,46)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(224,6-225,46); use=FStar.Bytes.fsti(224,6-225,46)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Bytes.lbytes (BoxInt 4)))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(225,36-225,45)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(225,36-225,45)
           (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
         ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(225,36-225,45)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(225,36-225,45)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(225,36-225,45)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(225,36-225,45)
          (or
           label_2
           ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(225,36-225,45)
           (<=
            (BoxInt_proj_0 (FStar.Bytes.repr_bytes (FStar.UInt32.v @x0)))
            (BoxInt_proj_0 (BoxInt 4))))
          ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(225,36-225,45)
          (or
           label_3
           ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(225,36-225,45)
           (< (BoxInt_proj_0 (BoxInt 4)) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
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

; QUERY ID: (FStar.Bytes.bytes_of_int32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: FStar.UInt16.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Bytes.lbytes 2).
;     (* - Subtyping check failed\n  - Expected type n: Prims.nat{repr_bytes n <= 2 /\ 2 < Prims.pow2 32}\n    got type FStar.UInt.uint_t FStar.UInt16.n *)
;     FStar.UInt.size (FStar.UInt16.v n) 16 ==>
;     FStar.UInt16.v n >= 0 /\ (FStar.Bytes.repr_bytes (FStar.UInt16.v n) <= 2) /\ (2 < Prims.pow2 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.bytes_of_int16’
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
   ;; def=FStar.Bytes.fsti(227,0-229,46); use=FStar.Bytes.fsti(227,0-229,46)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.Bytes.fsti(228,6-229,46); use=FStar.Bytes.fsti(228,6-229,46)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Bytes.lbytes (BoxInt 2)))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(229,36-229,45)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(229,36-229,45)
           (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
         ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(229,36-229,45)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(229,36-229,45)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(229,36-229,45)
           (>= (BoxInt_proj_0 (FStar.UInt16.v @x0)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(229,36-229,45)
          (or
           label_2
           ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(229,36-229,45)
           (<=
            (BoxInt_proj_0 (FStar.Bytes.repr_bytes (FStar.UInt16.v @x0)))
            (BoxInt_proj_0 (BoxInt 2))))
          ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(229,36-229,45)
          (or
           label_3
           ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(229,36-229,45)
           (< (BoxInt_proj_0 (BoxInt 2)) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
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

; QUERY ID: (FStar.Bytes.bytes_of_int16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: FStar.UInt8.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (b: FStar.Bytes.lbytes 1).
;     (* - Subtyping check failed\n  - Expected type n: Prims.nat{repr_bytes n <= 1 /\ 1 < Prims.pow2 32}\n    got type FStar.UInt.uint_t FStar.UInt8.n *)
;     FStar.UInt.size (FStar.UInt8.v n) 8 ==>
;     FStar.UInt8.v n >= 0 /\ (FStar.Bytes.repr_bytes (FStar.UInt8.v n) <= 1) /\ (1 < Prims.pow2 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.bytes_of_int8’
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
   ;; def=FStar.Bytes.fsti(231,0-233,45); use=FStar.Bytes.fsti(231,0-233,45)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.Bytes.fsti(232,6-233,45); use=FStar.Bytes.fsti(232,6-233,45)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.Bytes.lbytes (BoxInt 1)))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(233,36-233,44)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(233,36-233,44)
           (FStar.UInt.size (FStar.UInt8.v @x0) (BoxInt 8))))
         ;; def=FStar.Bytes.fsti(196,11-196,43); use=FStar.Bytes.fsti(233,36-233,44)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(233,36-233,44)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(233,36-233,44)
           (>= (BoxInt_proj_0 (FStar.UInt8.v @x0)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(233,36-233,44)
          (or
           label_2
           ;; def=FStar.Bytes.fsti(196,11-196,28); use=FStar.Bytes.fsti(233,36-233,44)
           (<=
            (BoxInt_proj_0 (FStar.Bytes.repr_bytes (FStar.UInt8.v @x0)))
            (BoxInt_proj_0 (BoxInt 1))))
          ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(233,36-233,44)
          (or
           label_3
           ;; def=FStar.Bytes.fsti(196,32-196,43); use=FStar.Bytes.fsti(233,36-233,44)
           (< (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))))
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

; QUERY ID: (FStar.Bytes.bytes_of_int8, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.minbytes (Term) Term)
(declare-fun Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 (Term) Term)
; Equation for FStar.Bytes.minbytes
;;; Fact-ids: Name FStar.Bytes.minbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(236,5-236,13); use=FStar.Bytes.fsti(236,5-236,13)
  (forall ((@x0 Term))
   (! (= (FStar.Bytes.minbytes @x0) (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x0))
    :pattern ((FStar.Bytes.minbytes @x0))
    :qid equation_FStar.Bytes.minbytes))
  :named equation_FStar.Bytes.minbytes))
; haseq for Tm_refine_18f0d918558bf813d8bb0c945d0e16b1
;;; Fact-ids: Name FStar.Bytes.minbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(236,24-236,46); use=FStar.Bytes.fsti(236,24-236,46)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x0))))
    :qid haseqTm_refine_18f0d918558bf813d8bb0c945d0e16b1))
  :named haseqTm_refine_18f0d918558bf813d8bb0c945d0e16b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.minbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(236,24-236,46); use=FStar.Bytes.fsti(236,24-236,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(236,32-236,45)
      (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x2)))
    :qid refinement_interpretation_Tm_refine_18f0d918558bf813d8bb0c945d0e16b1))
  :named refinement_interpretation_Tm_refine_18f0d918558bf813d8bb0c945d0e16b1))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.minbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(236,24-236,46); use=FStar.Bytes.fsti(236,24-236,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18f0d918558bf813d8bb0c945d0e16b1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18f0d918558bf813d8bb0c945d0e16b1))
  :named refinement_kinding_Tm_refine_18f0d918558bf813d8bb0c945d0e16b1))
; free var typing
;;; Fact-ids: Name FStar.Bytes.minbytes; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(236,5-236,13); use=FStar.Bytes.fsti(236,5-236,13)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.Bytes.minbytes @x0) (Tm_type U_zero)))
    :pattern ((FStar.Bytes.minbytes @x0))
    :qid typing_FStar.Bytes.minbytes))
  :named typing_FStar.Bytes.minbytes))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: FStar.UInt32.t).
;   (FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0) /\
;   (forall (b1: FStar.Bytes.minbytes (FStar.UInt32.v n)).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type FStar.UInt.uint_t FStar.UInt32.n *)
;       FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.xor’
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
   ;; def=FStar.Bytes.fsti(238,0-242,23); use=FStar.Bytes.fsti(238,0-242,23)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.Bytes.fsti(238,0-242,23); use=FStar.Bytes.fsti(238,0-242,23)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(240,17-240,26)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(240,17-240,26)
         (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(240,17-240,26)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(240,17-240,26)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Bytes.fsti(238,0-242,23); use=FStar.Bytes.fsti(238,0-242,23)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(241,17-241,26)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(241,17-241,26)
            (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(241,17-241,26)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(241,17-241,26)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Bytes.xor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_17fbf77bf2318bcf8a5e44629ba30176 () Term)
; haseq for Tm_refine_17fbf77bf2318bcf8a5e44629ba30176
;;; Fact-ids: Name FStar.Bytes.create_; Namespace FStar.Bytes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_17fbf77bf2318bcf8a5e44629ba30176))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.create_; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(116,12-116,44); use=FStar.Bytes.fsti(116,12-116,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,19-116,42)
      (Valid
       ;; def=FStar.Bytes.fsti(116,19-116,42); use=FStar.Bytes.fsti(116,19-116,42)
       (FStar.UInt.size @x1 (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
    :qid refinement_interpretation_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
  :named refinement_interpretation_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.create_; Namespace FStar.Bytes
(assert
 (! (HasType Tm_refine_17fbf77bf2318bcf8a5e44629ba30176 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_17fbf77bf2318bcf8a5e44629ba30176))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.nat{FStar.UInt.size n 32})
;   (b1: FStar.Bytes.minbytes n)
;   (b2: FStar.Bytes.minbytes n).
;   (* - Could not prove post-condition *)
;   (n >= 0 /\ FStar.UInt.size n 32 ==> FStar.UInt.size n 32) /\
;   (forall (any_result: n: Prims.nat{FStar.UInt.size n 32}).
;       n == any_result ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = n ==>
;           FStar.UInt32.uint_to_t n == pure_result ==>
;           (FStar.UInt32.v (FStar.Bytes.len b1) >= n ==>
;             FStar.UInt32.v (FStar.Bytes.len b1) >= FStar.UInt32.v (FStar.UInt32.uint_to_t n)) /\
;           (forall (any_result: FStar.Bytes.minbytes n).
;               b1 == any_result ==>
;               FStar.UInt32.v (FStar.Bytes.len b2) >= n ==>
;               FStar.UInt32.v (FStar.Bytes.len b2) >= FStar.UInt32.v (FStar.UInt32.uint_to_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let xor_’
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
       (HasType @x0 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176)
       (HasType @x1 (FStar.Bytes.minbytes @x0))
       (HasType @x2 (FStar.Bytes.minbytes @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(244,84-244,111)
      (and
       (implies
        ;; def=FStar.Bytes.fsti(244,24-244,47); use=FStar.Bytes.fsti(244,103-244,104)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(244,103-244,104)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.Bytes.fsti(244,24-244,47); use=FStar.Bytes.fsti(244,103-244,104)
         (Valid
          ;; def=FStar.Bytes.fsti(244,24-244,47); use=FStar.Bytes.fsti(244,103-244,104)
          (FStar.UInt.size @x0 (BoxInt 32))))
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(244,103-244,104)
        (or
         label_1
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(244,103-244,104)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(244,103-244,104)
          (FStar.UInt.size @x0 (BoxInt 32)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(244,84-244,111)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Tm_refine_17fbf77bf2318bcf8a5e44629ba30176)
           ;; def=FStar.UInt32.fsti(57,15-57,16); use=FStar.Bytes.fsti(244,84-244,111)
           (= @x0 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(244,93-244,102)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Bytes.fsti(244,93-244,102)
              (= (FStar.UInt32.v @x4) @x0)
              ;; def=FStar.Bytes.fsti(239,4-244,105); use=FStar.Bytes.fsti(244,84-244,111)
              (= (FStar.UInt32.uint_to_t @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(244,84-244,111)
             (and
              (implies
               ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,106-244,108)
               (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1))) (BoxInt_proj_0 @x0))
               ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,106-244,108)
               (or
                label_2
                ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,106-244,108)
                (>=
                 (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1)))
                 (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0))))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(244,84-244,111)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.Bytes.minbytes @x0))
                  ;; def=FStar.Bytes.fsti(240,5-244,53); use=FStar.Bytes.fsti(244,84-244,111)
                  (= @x1 @x5)
                  ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,109-244,111)
                  (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2))) (BoxInt_proj_0 @x0)))
                 ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,109-244,111)
                 (or
                  label_3
                  ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(244,109-244,111)
                  (>=
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2)))
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0))))))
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

; QUERY ID: (FStar.Bytes.xor_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.xor (Term Term Term) Term)
(declare-fun Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 (Term) Term)
; haseq for Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2
;;; Fact-ids: Name FStar.Bytes.lbytes32; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(79,28-79,46); use=FStar.Bytes.fsti(79,28-79,46)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0))))
    :qid haseqTm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
  :named haseqTm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.lbytes32; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(79,28-79,46); use=FStar.Bytes.fsti(79,28-79,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(79,36-79,45); use=FStar.Bytes.fsti(79,36-79,45)
      (= (FStar.Bytes.len @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x2)))
    :qid refinement_interpretation_Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
  :named refinement_interpretation_Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.lbytes32; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(79,28-79,46); use=FStar.Bytes.fsti(79,28-79,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
  :named refinement_kinding_Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2))
; free var typing
;;; Fact-ids: Name FStar.Bytes.xor; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(238,4-238,7); use=FStar.Bytes.fsti(238,4-238,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
      (HasType @x2 (FStar.Bytes.minbytes (FStar.UInt32.v @x0))))
     (HasType (FStar.Bytes.xor @x0 @x1 @x2) (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0)))
    :pattern ((FStar.Bytes.xor @x0 @x1 @x2))
    :qid typing_FStar.Bytes.xor))
  :named typing_FStar.Bytes.xor))
(push) ;; push{1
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
 (! ;; def=FStar.Bytes.fsti(250,5-251,32); use=FStar.Bytes.fsti(250,5-250,10)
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
(declare-fun Tm_refine_599615d92b818a9e1b03e961b053c185 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,22); use=FStar.Bytes.fsti(250,20-250,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_599615d92b818a9e1b03e961b053c185 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_599615d92b818a9e1b03e961b053c185 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_599615d92b818a9e1b03e961b053c185))
  :named refinement_kinding_Tm_refine_599615d92b818a9e1b03e961b053c185))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,22); use=FStar.Bytes.fsti(250,20-250,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_599615d92b818a9e1b03e961b053c185 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,39)
      (or
       ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,24)
       (= (FStar.Bytes.len @x1) @x2)
       ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,36-250,39)
       (= (FStar.Bytes.len @x1) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_599615d92b818a9e1b03e961b053c185 @x2)))
    :qid refinement_interpretation_Tm_refine_599615d92b818a9e1b03e961b053c185))
  :named refinement_interpretation_Tm_refine_599615d92b818a9e1b03e961b053c185))
; haseq for Tm_refine_599615d92b818a9e1b03e961b053c185
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,22); use=FStar.Bytes.fsti(250,20-250,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_599615d92b818a9e1b03e961b053c185 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_599615d92b818a9e1b03e961b053c185 @x0))))
    :qid haseqTm_refine_599615d92b818a9e1b03e961b053c185))
  :named haseqTm_refine_599615d92b818a9e1b03e961b053c185))
; Encoding query formula : (forall (n: FStar.UInt32.t).
;     (FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0) /\
;     (forall (b1: FStar.Bytes.minbytes (FStar.UInt32.v n)).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type FStar.UInt.uint_t FStar.UInt32.n *)
;         FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0)) /\
; (forall (n: FStar.UInt32.t)
;     (b1: FStar.Bytes.minbytes (FStar.UInt32.v n))
;     (b2: FStar.Bytes.minbytes (FStar.UInt32.v n))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (FStar.Bytes.len (FStar.Bytes.xor n b1 b2) = n ==>
;       FStar.Bytes.len (FStar.Bytes.xor n b1 b2) = n \/ FStar.Bytes.len (FStar.Bytes.xor n b1 b2) = n
;     ) /\
;     (forall (return_val: b: FStar.Bytes.bytes{FStar.Bytes.len b = n \/ FStar.Bytes.len b = n}).
;         return_val == FStar.Bytes.xor n b1 b2 ==>
;         FStar.Bytes.len (FStar.Bytes.xor n b2 b1) = n ==>
;         FStar.Bytes.len (FStar.Bytes.xor n b2 b1) = n \/
;         FStar.Bytes.len (FStar.Bytes.xor n b2 b1) = n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.xor_commutative’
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
   ;; def=FStar.Bytes.fsti(246,0-251,32); use=FStar.Bytes.fsti(246,0-251,32)
   (and
    ;; def=FStar.Bytes.fsti(246,0-251,32); use=FStar.Bytes.fsti(246,0-251,32)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       ;; def=FStar.Bytes.fsti(246,0-251,32); use=FStar.Bytes.fsti(246,0-251,32)
       (and
        (implies
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(248,17-248,26)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(248,17-248,26)
          (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(248,17-248,26)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(248,17-248,26)
          (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Bytes.fsti(246,0-251,32); use=FStar.Bytes.fsti(246,0-251,32)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(249,17-249,26)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(249,17-249,26)
             (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(249,17-249,26)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(249,17-249,26)
            (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Bytes.fsti(246,0-251,32); use=FStar.Bytes.fsti(246,0-251,32)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.UInt32.t Dummy_value))
        (HasType @x1 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
        (HasType @x2 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(250,20-250,48)
       (and
        (implies
         ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,32)
         (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x1 @x2)) @x0)
         ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,32)
         (or
          label_3
          ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,24)
          (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x1 @x2)) @x0)
          ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,21-250,32)
          (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x1 @x2)) @x0)))
        ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(250,20-250,48)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (Tm_refine_599615d92b818a9e1b03e961b053c185 @x0))
            ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(250,20-250,48)
            (= @x4 (FStar.Bytes.xor @x0 @x1 @x2))
            ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,36-250,47)
            (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x2 @x1)) @x0))
           ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,36-250,47)
           (or
            label_4
            ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,36-250,47)
            (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x2 @x1)) @x0)
            ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(250,36-250,39)
            (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x2 @x1)) @x0)))
          :qid @query.3))))
      :qid @query.2))))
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

; QUERY ID: (FStar.Bytes.xor_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bytes.append (Term Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.UInt32.add (Term Term) Term)
(declare-fun Tm_refine_709aff84c75b0fff77dcbf3b529649dd (Term Term) Term)
(declare-fun Tm_refine_e1003b7ddae68bf199f8382972a88e30 (Term Term) Term)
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
; haseq for Tm_refine_e1003b7ddae68bf199f8382972a88e30
;;; Fact-ids: Name FStar.Bytes.append; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(134,10-134,15); use=FStar.Bytes.fsti(134,10-134,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x0 @x1))))
    :qid haseqTm_refine_e1003b7ddae68bf199f8382972a88e30))
  :named haseqTm_refine_e1003b7ddae68bf199f8382972a88e30))
; Lemma: FStar.Bytes.xor_commutative
;;; Fact-ids: Name FStar.Bytes.xor_commutative; Namespace FStar.Bytes
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
      (HasType @x2 (FStar.Bytes.minbytes (FStar.UInt32.v @x0))))
     ;; def=FStar.Bytes.fsti(250,20-250,48); use=FStar.Bytes.fsti(250,20-250,48)
     (= (FStar.Bytes.xor @x0 @x1 @x2) (FStar.Bytes.xor @x0 @x2 @x1)))
    :pattern ((FStar.Bytes.xor @x0 @x1 @x2))
    :qid lemma_FStar.Bytes.xor_commutative))
  :named lemma_FStar.Bytes.xor_commutative))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Bytes.append; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(134,10-134,15); use=FStar.Bytes.fsti(134,10-134,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(136,28-136,72); use=FStar.Bytes.fsti(136,28-136,72)
      (=
       (FStar.Bytes.reveal @x1)
       (FStar.Seq.Base.append
        U_zero
        (FStar.UInt8.t Dummy_value)
        (FStar.Bytes.reveal @x2)
        (FStar.Bytes.reveal @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e1003b7ddae68bf199f8382972a88e30))
  :named refinement_interpretation_Tm_refine_e1003b7ddae68bf199f8382972a88e30))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement kinding
;;; Fact-ids: Name FStar.Bytes.append; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(134,10-134,15); use=FStar.Bytes.fsti(134,10-134,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1003b7ddae68bf199f8382972a88e30))
  :named refinement_kinding_Tm_refine_e1003b7ddae68bf199f8382972a88e30))
; free var typing
;;; Fact-ids: Name FStar.Bytes.append; Namespace FStar.Bytes
(assert
 (! ;; def=FStar.Bytes.fsti(131,4-131,10); use=FStar.Bytes.fsti(131,4-131,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(135,19-135,60)
      (Valid
       ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(135,19-135,60)
       (FStar.UInt.size
        (Prims.op_Addition
         (FStar.UInt32.v (FStar.Bytes.len @x0))
         (FStar.UInt32.v (FStar.Bytes.len @x1)))
        (BoxInt 32)))
      (HasType @x0 (FStar.Bytes.bytes Dummy_value))
      (HasType @x1 (FStar.Bytes.bytes Dummy_value)))
     (HasType (FStar.Bytes.append @x0 @x1) (Tm_refine_e1003b7ddae68bf199f8382972a88e30 @x0 @x1)))
    :pattern ((FStar.Bytes.append @x0 @x1))
    :qid typing_FStar.Bytes.append))
  :named typing_FStar.Bytes.append))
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
(declare-fun Tm_refine_a6aa63004515174b4832b3b7fcfafff1 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(255,5-255,60); use=FStar.Bytes.fsti(255,5-255,60)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6aa63004515174b4832b3b7fcfafff1))
  :named refinement_kinding_Tm_refine_a6aa63004515174b4832b3b7fcfafff1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(255,5-255,60); use=FStar.Bytes.fsti(255,5-255,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(255,14-255,59); use=FStar.Bytes.fsti(255,14-255,59)
      (Valid
       ;; def=FStar.Bytes.fsti(255,14-255,59); use=FStar.Bytes.fsti(255,14-255,59)
       (FStar.UInt.size
        (Prims.op_Addition
         (FStar.UInt32.v (FStar.Bytes.len @x2))
         (FStar.UInt32.v (FStar.Bytes.len @x1)))
        (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x2)))
    :qid refinement_interpretation_Tm_refine_a6aa63004515174b4832b3b7fcfafff1))
  :named refinement_interpretation_Tm_refine_a6aa63004515174b4832b3b7fcfafff1))
; haseq for Tm_refine_a6aa63004515174b4832b3b7fcfafff1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(255,5-255,60); use=FStar.Bytes.fsti(255,5-255,60)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0))))
    :qid haseqTm_refine_a6aa63004515174b4832b3b7fcfafff1))
  :named haseqTm_refine_a6aa63004515174b4832b3b7fcfafff1))
(declare-fun Tm_refine_741024ad9087c14aafcb026a356cec38 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(256,5-256,30); use=FStar.Bytes.fsti(256,5-256,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_741024ad9087c14aafcb026a356cec38))
  :named refinement_kinding_Tm_refine_741024ad9087c14aafcb026a356cec38))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(256,5-256,30); use=FStar.Bytes.fsti(256,5-256,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_741024ad9087c14aafcb026a356cec38 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(256,14-256,29); use=FStar.Bytes.fsti(256,14-256,29)
      (= (FStar.Bytes.len @x1) (FStar.Bytes.len @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_741024ad9087c14aafcb026a356cec38 @x2)))
    :qid refinement_interpretation_Tm_refine_741024ad9087c14aafcb026a356cec38))
  :named refinement_interpretation_Tm_refine_741024ad9087c14aafcb026a356cec38))
; haseq for Tm_refine_741024ad9087c14aafcb026a356cec38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(256,5-256,30); use=FStar.Bytes.fsti(256,5-256,30)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0))))
    :qid haseqTm_refine_741024ad9087c14aafcb026a356cec38))
  :named haseqTm_refine_741024ad9087c14aafcb026a356cec38))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(258,5-262,62); use=FStar.Bytes.fsti(258,5-258,10)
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
(declare-fun Tm_refine_5343499f2502c7808c4395ee1775ce73 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,23); use=FStar.Bytes.fsti(258,20-262,61)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5343499f2502c7808c4395ee1775ce73))
  :named refinement_kinding_Tm_refine_5343499f2502c7808c4395ee1775ce73))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,23); use=FStar.Bytes.fsti(258,20-262,61)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(258,20-262,61)
      (= (FStar.Bytes.len @x1) (FStar.UInt32.add (FStar.Bytes.len @x2) (FStar.Bytes.len @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5343499f2502c7808c4395ee1775ce73))
  :named refinement_interpretation_Tm_refine_5343499f2502c7808c4395ee1775ce73))
; haseq for Tm_refine_5343499f2502c7808c4395ee1775ce73
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(242,5-242,23); use=FStar.Bytes.fsti(258,20-262,61)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1))))
    :qid haseqTm_refine_5343499f2502c7808c4395ee1775ce73))
  :named haseqTm_refine_5343499f2502c7808c4395ee1775ce73))








; Encoding query formula : forall (b1: FStar.Bytes.bytes)
;   (b2:
;   FStar.Bytes.bytes
;     {FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b1) + FStar.UInt32.v (FStar.Bytes.len b2)) 32})
;   (x1: FStar.Bytes.bytes{FStar.Bytes.len x1 = FStar.Bytes.len b1})
;   (x2: FStar.Bytes.bytes{FStar.Bytes.len x2 = FStar.Bytes.len b2})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b1) + FStar.UInt32.v (FStar.Bytes.len b2)) 32 /\
;   (forall (pure_result: FStar.UInt32.t).
;       FStar.UInt32.v (FStar.Bytes.len b1) + FStar.UInt32.v (FStar.Bytes.len b2) =
;       FStar.UInt32.v pure_result ==>
;       FStar.UInt32.add (FStar.Bytes.len b1) (FStar.Bytes.len b2) == pure_result ==>
;       FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b1) + FStar.UInt32.v (FStar.Bytes.len b2)) 32 /\
;       (forall (pure_result: FStar.Bytes.bytes).
;           FStar.Bytes.reveal pure_result ==
;           FStar.Seq.Base.append (FStar.Bytes.reveal b1) (FStar.Bytes.reveal b2) ==>
;           FStar.Bytes.append b1 b2 == pure_result ==>
;           FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.append b1 b2)) >=
;           FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len b1) (FStar.Bytes.len b2)) /\
;           (forall (return_val:
;               FStar.Bytes.minbytes (FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len b1)
;                         (FStar.Bytes.len b2)))).
;               return_val == FStar.Bytes.append b1 b2 ==>
;               FStar.Bytes.append b1 b2 == return_val ==>
;               FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len x1) +
;                   FStar.UInt32.v (FStar.Bytes.len x2))
;                 32 /\
;               (forall (pure_result: FStar.Bytes.bytes).
;                   FStar.Bytes.reveal pure_result ==
;                   FStar.Seq.Base.append (FStar.Bytes.reveal x1) (FStar.Bytes.reveal x2) ==>
;                   FStar.Bytes.append x1 x2 == pure_result ==>
;                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.append x1 x2)) >=
;                   FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len b1) (FStar.Bytes.len b2)) /\
;                   (forall (return_val:
;                       FStar.Bytes.minbytes (FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len b1)
;                                 (FStar.Bytes.len b2)))).
;                       return_val == FStar.Bytes.append x1 x2 ==>
;                       FStar.Bytes.append x1 x2 == return_val ==>
;                       (forall (any_result:
;                           b:
;                           FStar.Bytes.bytes
;                             { FStar.Bytes.len b =
;                               FStar.UInt32.add (FStar.Bytes.len b1) (FStar.Bytes.len b2) }).
;                           FStar.Bytes.xor (FStar.UInt32.add (FStar.Bytes.len b1)
;                                 (FStar.Bytes.len b2))
;                             (FStar.Bytes.append b1 b2)
;                             (FStar.Bytes.append x1 x2) ==
;                           any_result ==>
;                           (forall (return_val:
;                               b:
;                               FStar.Bytes.bytes
;                                 { FStar.Bytes.len b =
;                                   FStar.UInt32.add (FStar.Bytes.len b1) (FStar.Bytes.len b2) }).
;                               return_val ==
;                               FStar.Bytes.xor (FStar.UInt32.add (FStar.Bytes.len b1)
;                                     (FStar.Bytes.len b2))
;                                 (FStar.Bytes.append b1 b2)
;                                 (FStar.Bytes.append x1 x2) ==>
;                               FStar.Bytes.xor (FStar.UInt32.add (FStar.Bytes.len b1)
;                                     (FStar.Bytes.len b2))
;                                 (FStar.Bytes.append b1 b2)
;                                 (FStar.Bytes.append x1 x2) ==
;                               return_val ==>
;                               FStar.UInt32.v (FStar.Bytes.len b1) >=
;                               FStar.UInt32.v (FStar.Bytes.len b1) /\
;                               (forall (any_result: FStar.Bytes.bytes).
;                                   b1 == any_result ==>
;                                   (FStar.Bytes.len x1 = FStar.Bytes.len b1 ==>
;                                     FStar.UInt32.v (FStar.Bytes.len x1) >=
;                                     FStar.UInt32.v (FStar.Bytes.len b1)) /\
;                                   (forall (any_result:
;                                       x1: FStar.Bytes.bytes{FStar.Bytes.len x1 = FStar.Bytes.len b1})
;                                     .
;                                       x1 == any_result ==>
;                                       (forall (any_result:
;                                           b:
;                                           FStar.Bytes.bytes{FStar.Bytes.len b = FStar.Bytes.len b1})
;                                         .
;                                           FStar.Bytes.xor (FStar.Bytes.len b1) b1 x1 == any_result ==>
;                                           (forall (return_val:
;                                               b:
;                                               FStar.Bytes.bytes
;                                                 {FStar.Bytes.len b = FStar.Bytes.len b1}).
;                                               return_val ==
;                                               FStar.Bytes.xor (FStar.Bytes.len b1) b1 x1 ==>
;                                               FStar.Bytes.xor (FStar.Bytes.len b1) b1 x1 ==
;                                               return_val ==>
;                                               (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b1) +
;                                                     FStar.UInt32.v (FStar.Bytes.len b2))
;                                                   32 ==>
;                                                 FStar.UInt32.v (FStar.Bytes.len b2) >=
;                                                 FStar.UInt32.v (FStar.Bytes.len b2)) /\
;                                               (forall (any_result:
;                                                   b2:
;                                                   FStar.Bytes.bytes
;                                                     { FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len
;                                                                 b1) +
;                                                           FStar.UInt32.v (FStar.Bytes.len b2))
;                                                         32 }).
;                                                   b2 == any_result ==>
;                                                   (FStar.Bytes.len x2 = FStar.Bytes.len b2 ==>
;                                                     FStar.UInt32.v (FStar.Bytes.len x2) >=
;                                                     FStar.UInt32.v (FStar.Bytes.len b2)) /\
;                                                   (forall (any_result:
;                                                       x2:
;                                                       FStar.Bytes.bytes
;                                                         {FStar.Bytes.len x2 = FStar.Bytes.len b2}).
;                                                       x2 == any_result ==>
;                                                       (forall (any_result:
;                                                           b:
;                                                           FStar.Bytes.bytes
;                                                             {FStar.Bytes.len b = FStar.Bytes.len b2})
;                                                         .
;                                                           FStar.Bytes.xor (FStar.Bytes.len b2) b2 x2 ==
;                                                           any_result ==>
;                                                           (forall (return_val:
;                                                               b:
;                                                               FStar.Bytes.bytes
;                                                                 { FStar.Bytes.len b =
;                                                                   FStar.Bytes.len b2 }).
;                                                               return_val ==
;                                                               FStar.Bytes.xor (FStar.Bytes.len b2)
;                                                                 b2
;                                                                 x2 ==>
;                                                               FStar.Bytes.xor (FStar.Bytes.len b2)
;                                                                 b2
;                                                                 x2 ==
;                                                               return_val ==>
;                                                               FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len
;                                                                         (FStar.Bytes.xor (FStar.Bytes.len
;                                                                                 b1)
;                                                                             b1
;                                                                             x1)) +
;                                                                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.xor
;                                                                             (FStar.Bytes.len b2)
;                                                                             b2
;                                                                             x2)))
;                                                                 32)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.xor_append’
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
   ;; def=FStar.Bytes.fsti(253,0-262,62); use=FStar.Bytes.fsti(253,0-262,62)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.Bytes.bytes Dummy_value))
       (HasType @x1 (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0))
       (HasType @x2 (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0))
       (HasType @x3 (Tm_refine_741024ad9087c14aafcb026a356cec38 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Bytes.fsti(258,37-258,39)
      (and
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Bytes.fsti(258,37-258,39)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Bytes.fsti(258,37-258,39)
        (Valid
         ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Bytes.fsti(258,37-258,39)
         (FStar.UInt.size
          (Prims.op_Addition
           (FStar.UInt32.v (FStar.Bytes.len @x0))
           (FStar.UInt32.v (FStar.Bytes.len @x1)))
          (BoxInt 32))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(258,37-258,39)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.UInt32.t Dummy_value))
           ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Bytes.fsti(258,37-258,39)
           (=
            (Prims.op_Addition
             (FStar.UInt32.v (FStar.Bytes.len @x0))
             (FStar.UInt32.v (FStar.Bytes.len @x1)))
            (FStar.UInt32.v @x5))
           ;; def=FStar.Bytes.fsti(239,4-258,46); use=FStar.Bytes.fsti(258,20-262,61)
           (= (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1)) @x5))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Bytes.fsti(259,28-259,30)
          (and
           ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(259,28-259,30)
           (or
            label_2
            ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(259,28-259,30)
            (Valid
             ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(259,28-259,30)
             (FStar.UInt.size
              (Prims.op_Addition
               (FStar.UInt32.v (FStar.Bytes.len @x0))
               (FStar.UInt32.v (FStar.Bytes.len @x1)))
              (BoxInt 32))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(259,28-259,30)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (FStar.Bytes.bytes Dummy_value))
               ;; def=FStar.Bytes.fsti(136,28-136,72); use=FStar.Bytes.fsti(259,28-259,30)
               (=
                (FStar.Bytes.reveal @x6)
                (FStar.Seq.Base.append
                 U_zero
                 (FStar.UInt8.t Dummy_value)
                 (FStar.Bytes.reveal @x0)
                 (FStar.Bytes.reveal @x1)))
               ;; def=FStar.Bytes.fsti(240,8-259,34); use=FStar.Bytes.fsti(258,21-259,34)
               (= (FStar.Bytes.append @x0 @x1) @x6))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
              (and
               ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(259,24-259,34)
               (or
                label_3
                ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(259,24-259,34)
                (>=
                 (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.append @x0 @x1))))
                 (BoxInt_proj_0
                  (FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1))))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(258,20-262,61)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.Bytes.minbytes
                     (FStar.UInt32.v (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1)))))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(258,20-262,61)
                   (= @x7 (FStar.Bytes.append @x0 @x1))
                   ;; def=FStar.Bytes.fsti(240,5-259,34); use=FStar.Bytes.fsti(258,20-262,61)
                   (= (FStar.Bytes.append @x0 @x1) @x7))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.Bytes.fsti(260,28-260,30)
                  (and
                   ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(260,28-260,30)
                   (or
                    label_4
                    ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(260,28-260,30)
                    (Valid
                     ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(260,28-260,30)
                     (FStar.UInt.size
                      (Prims.op_Addition
                       (FStar.UInt32.v (FStar.Bytes.len @x2))
                       (FStar.UInt32.v (FStar.Bytes.len @x3)))
                      (BoxInt 32))))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Bytes.fsti(260,28-260,30)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 (FStar.Bytes.bytes Dummy_value))
                       ;; def=FStar.Bytes.fsti(136,28-136,72); use=FStar.Bytes.fsti(260,28-260,30)
                       (=
                        (FStar.Bytes.reveal @x8)
                        (FStar.Seq.Base.append
                         U_zero
                         (FStar.UInt8.t Dummy_value)
                         (FStar.Bytes.reveal @x2)
                         (FStar.Bytes.reveal @x3)))
                       ;; def=FStar.Bytes.fsti(241,8-260,34); use=FStar.Bytes.fsti(258,21-260,34)
                       (= (FStar.Bytes.append @x2 @x3) @x8))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
                      (and
                       ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(260,24-260,34)
                       (or
                        label_5
                        ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(260,24-260,34)
                        (>=
                         (BoxInt_proj_0
                          (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.append @x2 @x3))))
                         (BoxInt_proj_0
                          (FStar.UInt32.v
                           (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1))))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(258,20-262,61)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType
                            @x9
                            (FStar.Bytes.minbytes
                             (FStar.UInt32.v
                              (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1)))))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(258,20-262,61)
                           (= @x9 (FStar.Bytes.append @x2 @x3))
                           ;; def=FStar.Bytes.fsti(241,5-260,34); use=FStar.Bytes.fsti(258,20-262,61)
                           (= (FStar.Bytes.append @x2 @x3) @x9))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1))
                              ;; def=FStar.Bytes.fsti(242,5-260,34); use=FStar.Bytes.fsti(258,21-260,34)
                              (=
                               (FStar.Bytes.xor
                                (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1))
                                (FStar.Bytes.append @x0 @x1)
                                (FStar.Bytes.append @x2 @x3))
                               @x10))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(258,20-262,61)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (Tm_refine_5343499f2502c7808c4395ee1775ce73 @x0 @x1))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(258,20-262,61)
                                 (=
                                  @x11
                                  (FStar.Bytes.xor
                                   (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1))
                                   (FStar.Bytes.append @x0 @x1)
                                   (FStar.Bytes.append @x2 @x3)))
                                 ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(258,20-262,61)
                                 (=
                                  (FStar.Bytes.xor
                                   (FStar.UInt32.add (FStar.Bytes.len @x0) (FStar.Bytes.len @x1))
                                   (FStar.Bytes.append @x0 @x1)
                                   (FStar.Bytes.append @x2 @x3))
                                  @x11))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
                                (and
                                 ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,33-262,35)
                                 (or
                                  label_6
                                  ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,33-262,35)
                                  (>=
                                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))
                                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0)))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 (FStar.Bytes.bytes Dummy_value))
                                     ;; def=FStar.Bytes.fsti(240,5-254,6); use=FStar.Bytes.fsti(258,20-262,61)
                                     (= @x0 @x12))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
                                    (and
                                     (implies
                                      ;; def=FStar.Bytes.fsti(256,14-256,29); use=FStar.Bytes.fsti(262,36-262,38)
                                      (= (FStar.Bytes.len @x2) (FStar.Bytes.len @x0))
                                      ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,36-262,38)
                                      (or
                                       label_7
                                       ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,36-262,38)
                                       (>=
                                        (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2)))
                                        (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x0))))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0))
                                         ;; def=FStar.Bytes.fsti(241,5-256,7); use=FStar.Bytes.fsti(258,20-262,61)
                                         (= @x2 @x13))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x14
                                             (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0))
                                            ;; def=FStar.Bytes.fsti(242,5-262,38); use=FStar.Bytes.fsti(262,20-262,38)
                                            (= (FStar.Bytes.xor (FStar.Bytes.len @x0) @x0 @x2) @x14))
                                           ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(258,20-262,61)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Tm_refine_741024ad9087c14aafcb026a356cec38 @x0))
                                               ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(258,20-262,61)
                                               (=
                                                @x15
                                                (FStar.Bytes.xor (FStar.Bytes.len @x0) @x0 @x2))
                                               ;; def=FStar.Bytes.fsti(132,4-262,38); use=FStar.Bytes.fsti(258,20-262,61)
                                               (=
                                                (FStar.Bytes.xor (FStar.Bytes.len @x0) @x0 @x2)
                                                @x15))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
                                              (and
                                               (implies
                                                ;; def=FStar.Bytes.fsti(255,14-255,59); use=FStar.Bytes.fsti(262,55-262,57)
                                                (Valid
                                                 ;; def=FStar.Bytes.fsti(255,14-255,59); use=FStar.Bytes.fsti(262,55-262,57)
                                                 (FStar.UInt.size
                                                  (Prims.op_Addition
                                                   (FStar.UInt32.v (FStar.Bytes.len @x0))
                                                   (FStar.UInt32.v (FStar.Bytes.len @x1)))
                                                  (BoxInt 32)))
                                                ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,55-262,57)
                                                (or
                                                 label_8
                                                 ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,55-262,57)
                                                 (>=
                                                  (BoxInt_proj_0
                                                   (FStar.UInt32.v (FStar.Bytes.len @x1)))
                                                  (BoxInt_proj_0
                                                   (FStar.UInt32.v (FStar.Bytes.len @x1))))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x16
                                                    (Tm_refine_a6aa63004515174b4832b3b7fcfafff1 @x0))
                                                   ;; def=FStar.Bytes.fsti(240,5-255,7); use=FStar.Bytes.fsti(258,20-262,61)
                                                   (= @x1 @x16))
                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(258,20-262,61)
                                                  (and
                                                   (implies
                                                    ;; def=FStar.Bytes.fsti(257,14-257,29); use=FStar.Bytes.fsti(262,58-262,60)
                                                    (= (FStar.Bytes.len @x3) (FStar.Bytes.len @x1))
                                                    ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,58-262,60)
                                                    (or
                                                     label_9
                                                     ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(262,58-262,60)
                                                     (>=
                                                      (BoxInt_proj_0
                                                       (FStar.UInt32.v (FStar.Bytes.len @x3)))
                                                      (BoxInt_proj_0
                                                       (FStar.UInt32.v (FStar.Bytes.len @x1))))))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x17
                                                        (Tm_refine_741024ad9087c14aafcb026a356cec38
                                                         @x1))
                                                       ;; def=FStar.Bytes.fsti(241,5-257,7); use=FStar.Bytes.fsti(258,20-262,61)
                                                       (= @x3 @x17))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(258,20-262,61)
                                                      (forall ((@x18 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x18
                                                           (Tm_refine_741024ad9087c14aafcb026a356cec38
                                                            @x1))
                                                          ;; def=FStar.Bytes.fsti(242,5-262,60); use=FStar.Bytes.fsti(262,42-262,60)
                                                          (=
                                                           (FStar.Bytes.xor
                                                            (FStar.Bytes.len @x1)
                                                            @x1
                                                            @x3)
                                                           @x18))
                                                         ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(258,20-262,61)
                                                         (forall ((@x19 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x19
                                                              (Tm_refine_741024ad9087c14aafcb026a356cec38
                                                               @x1))
                                                             ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(258,20-262,61)
                                                             (=
                                                              @x19
                                                              (FStar.Bytes.xor
                                                               (FStar.Bytes.len @x1)
                                                               @x1
                                                               @x3))
                                                             ;; def=FStar.Bytes.fsti(133,5-262,60); use=FStar.Bytes.fsti(258,20-262,61)
                                                             (=
                                                              (FStar.Bytes.xor
                                                               (FStar.Bytes.len @x1)
                                                               @x1
                                                               @x3)
                                                              @x19))
                                                            ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(262,39-262,41)
                                                            (or
                                                             label_10
                                                             ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(262,39-262,41)
                                                             (Valid
                                                              ;; def=FStar.Bytes.fsti(135,19-135,60); use=FStar.Bytes.fsti(262,39-262,41)
                                                              (FStar.UInt.size
                                                               (Prims.op_Addition
                                                                (FStar.UInt32.v
                                                                 (FStar.Bytes.len
                                                                  (FStar.Bytes.xor
                                                                   (FStar.Bytes.len @x0)
                                                                   @x0
                                                                   @x2)))
                                                                (FStar.UInt32.v
                                                                 (FStar.Bytes.len
                                                                  (FStar.Bytes.xor
                                                                   (FStar.Bytes.len @x1)
                                                                   @x1
                                                                   @x3))))
                                                               (BoxInt 32)))))
                                                           :qid @query.15)))
                                                        :qid @query.14)))
                                                     :qid @query.13))))
                                                 :qid @query.12))))
                                             :qid @query.11)))
                                          :qid @query.10)))
                                       :qid @query.9))))
                                   :qid @query.8))))
                               :qid @query.7)))
                            :qid @query.6)))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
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

; QUERY ID: (FStar.Bytes.xor_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Bytes.fsti(268,5-268,51); use=FStar.Bytes.fsti(268,5-268,10)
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








(declare-fun Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,20-268,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))
  :named refinement_kinding_Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,20-268,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Bytes.bytes Dummy_value))
      ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,20-268,50)
      (or
       ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,21-268,24)
       (= (FStar.Bytes.len @x1) @x2)
       ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,20-268,50)
       (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (FStar.UInt32.v @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x2)))
    :qid refinement_interpretation_Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))
  :named refinement_interpretation_Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))
; haseq for Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,20-268,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Bytes.bytes Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0))))
    :qid haseqTm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))
  :named haseqTm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc))




; Encoding query formula : (forall (n: FStar.UInt32.t).
;     (FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0) /\
;     (forall (b1: FStar.Bytes.lbytes (FStar.UInt32.v n)).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type FStar.UInt.uint_t FStar.UInt32.n *)
;         FStar.UInt.size (FStar.UInt32.v n) 32 ==> FStar.UInt32.v n >= 0)) /\
; (forall (n: FStar.UInt32.t)
;     (b1: FStar.Bytes.lbytes (FStar.UInt32.v n))
;     (b2: FStar.Bytes.lbytes (FStar.UInt32.v n))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (forall (b: FStar.Bytes.bytes).
;         ~(FStar.Bytes.len b = n) ==>
;         (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 ==>
;           FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len b)) 32 \/
;           FStar.UInt32.v (FStar.Bytes.len b) >= 0) /\
;         (forall (return_val: x: Prims.int{FStar.UInt.size x 32 \/ x >= 0}).
;             return_val == FStar.UInt32.v (FStar.Bytes.len b) ==>
;             FStar.UInt.size (FStar.UInt32.v n) 32 ==>
;             FStar.UInt.size (FStar.UInt32.v n) 32 \/ FStar.UInt32.v n >= 0)) /\
;     (forall (any_result: Type0).
;         b:
;         FStar.Bytes.bytes
;           {FStar.Bytes.len b = n \/ FStar.UInt32.v (FStar.Bytes.len b) = FStar.UInt32.v n} ==
;         any_result ==>
;         (FStar.UInt32.v (FStar.Bytes.len b1) = FStar.UInt32.v n ==>
;           FStar.UInt32.v (FStar.Bytes.len b1) >= FStar.UInt32.v n) /\
;         (forall (any_result: FStar.Bytes.lbytes (FStar.UInt32.v n)).
;             b1 == any_result ==>
;             (FStar.UInt32.v (FStar.Bytes.len b2) = FStar.UInt32.v n ==>
;               FStar.UInt32.v (FStar.Bytes.len b2) >= FStar.UInt32.v n) /\
;             (forall (any_result: FStar.Bytes.lbytes (FStar.UInt32.v n)).
;                 b2 == any_result ==>
;                 (forall (any_result: b: FStar.Bytes.bytes{FStar.Bytes.len b = n}).
;                     FStar.Bytes.xor n b1 b2 == any_result ==>
;                     (FStar.Bytes.len (FStar.Bytes.xor n b1 b2) = n ==>
;                       FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.xor n b1 b2)) >= FStar.UInt32.v n
;                     ) /\
;                     (forall (return_val: FStar.Bytes.minbytes (FStar.UInt32.v n)).
;                         return_val == FStar.Bytes.xor n b1 b2 ==>
;                         FStar.Bytes.xor n b1 b2 == return_val ==>
;                         (FStar.UInt32.v (FStar.Bytes.len b2) = FStar.UInt32.v n ==>
;                           FStar.UInt32.v (FStar.Bytes.len b2) >= FStar.UInt32.v n) /\
;                         (forall (any_result: FStar.Bytes.lbytes (FStar.UInt32.v n)).
;                             b2 == any_result ==>
;                             (forall (any_result: b: FStar.Bytes.bytes{FStar.Bytes.len b = n}).
;                                 FStar.Bytes.xor n (FStar.Bytes.xor n b1 b2) b2 == any_result ==>
;                                 (FStar.Bytes.len (FStar.Bytes.xor n (FStar.Bytes.xor n b1 b2) b2) =
;                                   n ==>
;                                   FStar.Bytes.len (FStar.Bytes.xor n (FStar.Bytes.xor n b1 b2) b2) =
;                                   n \/
;                                   FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.xor n
;                                             (FStar.Bytes.xor n b1 b2)
;                                             b2)) =
;                                   FStar.UInt32.v n) /\
;                                 (forall (return_val:
;                                     b:
;                                     FStar.Bytes.bytes
;                                       { FStar.Bytes.len b = n \/
;                                         FStar.UInt32.v (FStar.Bytes.len b) = FStar.UInt32.v n }).
;                                     return_val == FStar.Bytes.xor n (FStar.Bytes.xor n b1 b2) b2 ==>
;                                     FStar.Bytes.xor n (FStar.Bytes.xor n b1 b2) b2 == return_val ==>
;                                     FStar.UInt32.v (FStar.Bytes.len b1) = FStar.UInt32.v n ==>
;                                     FStar.Bytes.len b1 = n \/
;                                     FStar.UInt32.v (FStar.Bytes.len b1) = FStar.UInt32.v n)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Bytes.xor_idempotent’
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
   ;; def=FStar.Bytes.fsti(264,0-268,51); use=FStar.Bytes.fsti(264,0-268,51)
   (and
    ;; def=FStar.Bytes.fsti(264,0-268,51); use=FStar.Bytes.fsti(264,0-268,51)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       ;; def=FStar.Bytes.fsti(264,0-268,51); use=FStar.Bytes.fsti(264,0-268,51)
       (and
        (implies
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(266,15-266,24)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(266,15-266,24)
          (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(266,15-266,24)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(266,15-266,24)
          (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Bytes.fsti(264,0-268,51); use=FStar.Bytes.fsti(264,0-268,51)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(267,15-267,24)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(267,15-267,24)
             (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(267,15-267,24)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(267,15-267,24)
            (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Bytes.fsti(264,0-268,51); use=FStar.Bytes.fsti(264,0-268,51)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.UInt32.t Dummy_value))
        (HasType @x1 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
        (HasType @x2 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
       (and
        ;; def=FStar.Bytes.fsti(268,20-268,50); use=FStar.Bytes.fsti(268,20-268,50)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (FStar.Bytes.bytes Dummy_value))
            ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,21-268,24)
            (not
             ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,21-268,24)
             (= (FStar.Bytes.len @x4) @x0)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
           (and
            (implies
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
              (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x4)) (BoxInt 32)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(76,30-76,38)
             (or
              label_3
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
               (FStar.UInt.size (FStar.UInt32.v (FStar.Bytes.len @x4)) (BoxInt 32)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(268,20-268,50)
              (>= (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x4))) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(268,20-268,50)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Tm_refine_924bb3e83dc57a3f506ccaedb3e29376)
                ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(268,20-268,50)
                (= @x5 (FStar.UInt32.v (FStar.Bytes.len @x4)))
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
                 (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(268,47-268,49)
               (or
                label_4
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Bytes.fsti(268,20-268,50)
                 (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Bytes.fsti(268,20-268,50)
                (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.4))))
          :qid @query.3))
        ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (Tm_type U_zero))
            ;; def=Prims.fst(160,31-160,32); use=FStar.Bytes.fsti(268,20-268,50)
            (= (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0) @x4))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
           (and
            (implies
             ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,34-268,36)
             (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (FStar.UInt32.v @x0))
             ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,34-268,36)
             (or
              label_5
              ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,34-268,36)
              (>=
               (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x1)))
               (BoxInt_proj_0 (FStar.UInt32.v @x0)))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
                ;; def=FStar.Bytes.fsti(240,5-266,7); use=FStar.Bytes.fsti(268,20-268,50)
                (= @x1 @x5))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
               (and
                (implies
                 ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,37-268,39)
                 (= (FStar.UInt32.v (FStar.Bytes.len @x2)) (FStar.UInt32.v @x0))
                 ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,37-268,39)
                 (or
                  label_6
                  ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,37-268,39)
                  (>=
                   (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2)))
                   (BoxInt_proj_0 (FStar.UInt32.v @x0)))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
                    ;; def=FStar.Bytes.fsti(241,5-267,7); use=FStar.Bytes.fsti(268,20-268,50)
                    (= @x2 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0))
                       ;; def=FStar.Bytes.fsti(240,8-268,40); use=FStar.Bytes.fsti(268,21-268,40)
                       (= (FStar.Bytes.xor @x0 @x1 @x2) @x7))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
                      (and
                       (implies
                        ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,27-268,40)
                        (= (FStar.Bytes.len (FStar.Bytes.xor @x0 @x1 @x2)) @x0)
                        ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,27-268,40)
                        (or
                         label_7
                         ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,27-268,40)
                         (>=
                          (BoxInt_proj_0
                           (FStar.UInt32.v (FStar.Bytes.len (FStar.Bytes.xor @x0 @x1 @x2))))
                          (BoxInt_proj_0 (FStar.UInt32.v @x0)))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(268,20-268,50)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 (FStar.Bytes.minbytes (FStar.UInt32.v @x0)))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(268,20-268,50)
                           (= @x8 (FStar.Bytes.xor @x0 @x1 @x2))
                           ;; def=FStar.Bytes.fsti(240,5-268,40); use=FStar.Bytes.fsti(268,20-268,50)
                           (= (FStar.Bytes.xor @x0 @x1 @x2) @x8))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
                          (and
                           (implies
                            ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,41-268,43)
                            (= (FStar.UInt32.v (FStar.Bytes.len @x2)) (FStar.UInt32.v @x0))
                            ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,41-268,43)
                            (or
                             label_8
                             ;; def=FStar.Bytes.fsti(236,32-236,45); use=FStar.Bytes.fsti(268,41-268,43)
                             (>=
                              (BoxInt_proj_0 (FStar.UInt32.v (FStar.Bytes.len @x2)))
                              (BoxInt_proj_0 (FStar.UInt32.v @x0)))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 (FStar.Bytes.lbytes (FStar.UInt32.v @x0)))
                               ;; def=FStar.Bytes.fsti(241,5-267,7); use=FStar.Bytes.fsti(268,20-268,50)
                               (= @x2 @x9))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Bytes.fsti(268,20-268,50)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 (Tm_refine_01eac1db03c934bf91dcdae8ea4ae6a2 @x0))
                                  ;; def=FStar.Bytes.fsti(76,30-268,43); use=FStar.Bytes.fsti(268,20-268,50)
                                  (= (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2) @x10))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Bytes.fsti(268,20-268,50)
                                 (and
                                  (implies
                                   ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,21-268,43)
                                   (=
                                    (FStar.Bytes.len
                                     (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2))
                                    @x0)
                                   ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,21-268,43)
                                   (or
                                    label_9
                                    ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,21-268,24)
                                    (=
                                     (FStar.Bytes.len
                                      (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2))
                                     @x0)
                                    ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,21-268,43)
                                    (=
                                     (FStar.UInt32.v
                                      (FStar.Bytes.len
                                       (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2)))
                                     (FStar.UInt32.v @x0))))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Bytes.fsti(268,20-268,50)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 (Tm_refine_8f6613c4c64bb546fd2ad9dbb8a08abc @x0))
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Bytes.fsti(268,20-268,50)
                                      (=
                                       @x11
                                       (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2))
                                      ;; def=Prims.fst(160,41-160,42); use=FStar.Bytes.fsti(268,20-268,50)
                                      (=
                                       (FStar.Bytes.xor @x0 (FStar.Bytes.xor @x0 @x1 @x2) @x2)
                                       @x11)
                                      ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,47-268,49)
                                      (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (FStar.UInt32.v @x0)))
                                     ;; def=FStar.Bytes.fsti(76,30-242,22); use=FStar.Bytes.fsti(268,47-268,49)
                                     (or
                                      label_10
                                      ;; def=FStar.Bytes.fsti(242,13-242,22); use=FStar.Bytes.fsti(268,47-268,49)
                                      (= (FStar.Bytes.len @x1) @x0)
                                      ;; def=FStar.Bytes.fsti(76,30-76,42); use=FStar.Bytes.fsti(268,47-268,49)
                                      (= (FStar.UInt32.v (FStar.Bytes.len @x1)) (FStar.UInt32.v @x0))))
                                    :qid @query.12))))
                                :qid @query.11)))
                             :qid @query.10))))
                         :qid @query.9))))
                     :qid @query.8)))
                  :qid @query.7))))
              :qid @query.6))))
          :qid @query.5))))
      :qid @query.2))))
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

; QUERY ID: (FStar.Bytes.xor_idempotent, 1)
; STATUS: unsat
