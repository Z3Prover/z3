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

; Constructor
(declare-fun BoxBitVec64 ((_ BitVec 64)) Term)
; Projector
(declare-fun BoxBitVec64_proj_0 (Term) (_ BitVec 64))
(declare-fun FStar.BV.bv_t (Term) Term)
(declare-fun FStar.BV.bvult (Term Term Term) Term)
(declare-fun FStar.BV.int2bv (Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.SKIP () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.SKIP@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.Stop () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.Stop@base () Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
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
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Discriminator definition
(define-fun is-BoxBitVec64 ((__@x0 Term)) Bool (= __@x0 (BoxBitVec64 (BoxBitVec64_proj_0 __@x0))))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.NotAListLiteral; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral)
   (= FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.NotAListLiteral))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.SKIP; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP)
   (= FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.SKIP))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.Stop; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop)
   (= FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.Stop))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.lift_div_tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
    (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp @u0 @x1)))
       (HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
  :named non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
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
;;; Fact-ids: Name FStar.UInt128.carry_bv; Namespace FStar.UInt128
(assert
 (! (forall ((@u0 (_ BitVec 64)))
   (! (= (BoxBitVec64_proj_0 (BoxBitVec64 @u0)) @u0)
    :pattern ((BoxBitVec64 @u0))
    :qid projection_inverse_BoxBitVec64_proj_0))
  :named projection_inverse_BoxBitVec64_proj_0))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name FStar.BV.bv_t; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(46,4-46,8); use=FStar.BV.fsti(46,4-46,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BV.bv_t @x0) Prims.eqtype))
    :pattern ((FStar.BV.bv_t @x0))
    :qid typing_FStar.BV.bv_t))
  :named typing_FStar.BV.bv_t))
; free var typing
;;; Fact-ids: Name FStar.BV.bvult; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(252,4-252,9); use=FStar.BV.fsti(252,4-252,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvult @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.BV.bvult @x0 @x1 @x2))
    :qid typing_FStar.BV.bvult))
  :named typing_FStar.BV.bvult))
; free var typing
;;; Fact-ids: Name FStar.BV.int2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(66,4-66,10); use=FStar.BV.fsti(66,4-66,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.BV.int2bv @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.int2bv @x0 @x1))
    :qid typing_FStar.BV.int2bv))
  :named typing_FStar.BV.int2bv))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_inversion_for_BoxBitVec64
;;; Fact-ids: Name FStar.UInt128.carry_bv; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(56,4-56,9); use=FStar.UInt128.fst(56,4-56,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (FStar.BV.bv_t (BoxInt 64))) (is-BoxBitVec64 @x0))
    :pattern ((HasType @x0 (FStar.BV.bv_t (BoxInt 64))))
    :qid typing_inversion_for_BoxBitVec64))
  :named typing_inversion_for_BoxBitVec64))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
; _: squash (a < b) -> squash (bvult (int2bv a) (int2bv b))
(declare-fun Tm_arrow_1aec69bc185140527ed38882249d2cba (Term Term Term) Term)
; kinding_Tm_arrow_1aec69bc185140527ed38882249d2cba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_1aec69bc185140527ed38882249d2cba @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1aec69bc185140527ed38882249d2cba @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1aec69bc185140527ed38882249d2cba))
  :named kinding_Tm_arrow_1aec69bc185140527ed38882249d2cba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1aec69bc185140527ed38882249d2cba @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1aec69bc185140527ed38882249d2cba @x2 @x3 @x4)))
    :qid FStar.UInt128_pre_typing_Tm_arrow_1aec69bc185140527ed38882249d2cba))
  :named FStar.UInt128_pre_typing_Tm_arrow_1aec69bc185140527ed38882249d2cba))
; interpretation_Tm_arrow_1aec69bc185140527ed38882249d2cba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1aec69bc185140527ed38882249d2cba @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash (Prims.b2t (Prims.op_LessThan @x1 @x2))))
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash
           (Prims.b2t (FStar.BV.bvult @x3 (FStar.BV.int2bv @x3 @x1) (FStar.BV.int2bv @x3 @x2))))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.UInt128_interpretation_Tm_arrow_1aec69bc185140527ed38882249d2cba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1aec69bc185140527ed38882249d2cba @x1 @x2 @x3)))
    :qid FStar.UInt128_interpretation_Tm_arrow_1aec69bc185140527ed38882249d2cba))
  :named FStar.UInt128_interpretation_Tm_arrow_1aec69bc185140527ed38882249d2cba))
(declare-fun Tm_refine_9ed343e6bd1962a8bac0323ed640af14 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ed343e6bd1962a8bac0323ed640af14))
  :named refinement_kinding_Tm_refine_9ed343e6bd1962a8bac0323ed640af14))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
      (implies
       ;; def=FStar.UInt128.fst(88,14-88,21); use=FStar.UInt128.fst(88,4-91,44)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.UInt128.fst(88,26-88,64); use=FStar.UInt128.fst(88,4-91,44)
       (BoxBool_proj_0 (FStar.BV.bvult @x4 (FStar.BV.int2bv @x4 @x2) (FStar.BV.int2bv @x4 @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ed343e6bd1962a8bac0323ed640af14))
  :named refinement_interpretation_Tm_refine_9ed343e6bd1962a8bac0323ed640af14))
; haseq for Tm_refine_9ed343e6bd1962a8bac0323ed640af14
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x0 @x1 @x2))))
    :qid haseqTm_refine_9ed343e6bd1962a8bac0323ed640af14))
  :named haseqTm_refine_9ed343e6bd1962a8bac0323ed640af14))

; _: squash (bvult (int2bv a) (int2bv b)) -> squash (a < b)
(declare-fun Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c (Term Term Term) Term)
; kinding_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
  :named kinding_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x2 @x3 @x4)))
    :qid FStar.UInt128_pre_typing_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
  :named FStar.UInt128_pre_typing_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
; interpretation_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.UInt128.fst(88,4-91,44)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (Prims.squash
           (Prims.b2t (FStar.BV.bvult @x1 (FStar.BV.int2bv @x1 @x2) (FStar.BV.int2bv @x1 @x3)))))
         (HasType (ApplyTT @x0 @x4) (Prims.squash (Prims.b2t (Prims.op_LessThan @x2 @x3)))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.UInt128_interpretation_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x1 @x2 @x3)))
    :qid FStar.UInt128_interpretation_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
  :named FStar.UInt128_interpretation_Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c))
(declare-fun Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345))
  :named refinement_kinding_Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
      (implies
       ;; def=FStar.UInt128.fst(90,14-90,52); use=FStar.UInt128.fst(88,4-91,44)
       (BoxBool_proj_0 (FStar.BV.bvult @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)))
       ;; def=FStar.UInt128.fst(90,57-90,64); use=FStar.UInt128.fst(88,4-91,44)
       (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345))
  :named refinement_interpretation_Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345))
; haseq for Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.UInt128.fst(88,4-91,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2))))
    :qid haseqTm_refine_8e7b9f69a423d2e409cb7af71d0fe345))
  :named haseqTm_refine_8e7b9f69a423d2e409cb7af71d0fe345))

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (a < b <==> FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)) ==> p pure_result) ==>
;     (forall (_: Prims.squash (a < b)). (* - Could not prove post-condition *) a < b) /\
;     (forall (any_result:
;         (_: Prims.squash (a < b)
;             -> Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b))))
;         (any_result:
;         Prims.squash (a < b ==> FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)))
;         (any_result:
;         Prims.squash (a < b ==> FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b))).
;         (forall (_: Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b))).
;             (* - Could not prove post-condition *)
;             FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)) /\
;         (forall (any_result:
;             (_: Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b))
;                 -> Prims.squash (a < b)))
;             (any_result:
;             Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) ==> a < b))
;             (any_result:
;             Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) ==> a < b)).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_ult’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(88,4-91,44)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(87,19-87,66); use=FStar.UInt128.fst(88,4-91,44)
              (or
               label_2
               ;; def=FStar.UInt128.fst(87,19-87,66); use=FStar.UInt128.fst(88,4-91,44)
               (iff
                ;; def=FStar.UInt128.fst(87,19-87,24); use=FStar.UInt128.fst(88,4-91,44)
                (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))
                ;; def=FStar.UInt128.fst(87,30-87,66); use=FStar.UInt128.fst(88,4-91,44)
                (BoxBool_proj_0
                 (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(88,4-91,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(88,4-91,44)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(88,4-91,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(88,4-91,44)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(88,4-91,44)
         (and
          ;; def=FStar.UInt128.fst(88,4-91,44); use=FStar.UInt128.fst(88,4-91,44)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Prims.squash (Prims.b2t (Prims.op_LessThan @x1 @x2))))
             ;; def=FStar.BV.fsti(255,22-255,27); use=FStar.UInt128.fst(89,22-89,40)
             (or
              label_3
              ;; def=FStar.BV.fsti(255,22-255,27); use=FStar.UInt128.fst(89,22-89,40)
              (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_1aec69bc185140527ed38882249d2cba @x1 @x2 @x0))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x1 @x2 @x0))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Tm_refine_9ed343e6bd1962a8bac0323ed640af14 @x1 @x2 @x0))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(88,4-91,44)
                   (and
                    ;; def=FStar.UInt128.fst(88,4-91,44); use=FStar.UInt128.fst(88,4-91,44)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType
                        @x7
                        (Prims.squash
                         (Prims.b2t
                          (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))))
                       ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.UInt128.fst(91,22-91,40)
                       (or
                        label_4
                        ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.UInt128.fst(91,22-91,40)
                        (BoxBool_proj_0
                         (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))))
                      :qid @query.7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 (Tm_arrow_707a76d59e9d13f1a4fe38a5d22ae17c @x0 @x1 @x2))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(88,4-91,44)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 (Tm_refine_8e7b9f69a423d2e409cb7af71d0fe345 @x0 @x1 @x2))
                             ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(88,4-91,44)
                             (Valid
                              ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(88,4-91,44)
                              (ApplyTT @x3 @x9)))
                            :qid @query.10)))
                         :qid @query.9)))
                      :qid @query.8))))
                  :qid @query.6)))
               :qid @query.5)))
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

; QUERY ID: (FStar.UInt128.int2bv_ult, 1)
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
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_ult’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(88,4-91,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(86,38-86,39)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(88,4-91,44)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(88,4-91,44)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(86,38-86,39)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(88,4-91,44)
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

; QUERY ID: (FStar.UInt128.int2bv_ult, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.carry_bv (Term Term) Term)
(declare-fun FStar.UInt128.fact0 (Term Term) Term)
(declare-fun FStar.UInt128.fact1 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 (Term Term) Term)
(declare-fun Tm_refine_a100d202178f112d8791416979bd284b (Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.UInt128.carry_bv
;;; Fact-ids: Name FStar.UInt128.carry_bv; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(55,4-55,12); use=FStar.UInt128.fst(55,4-55,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.carry_bv @x0 @x1)
     (BoxBitVec64
      (bvlshr
       (bvxor
        ((_ int2bv 64) (BoxInt_proj_0 @x0))
        (bvor
         (bvxor ((_ int2bv 64) (BoxInt_proj_0 @x0)) ((_ int2bv 64) (BoxInt_proj_0 @x1)))
         (bvxor
          (bvsub ((_ int2bv 64) (BoxInt_proj_0 @x0)) ((_ int2bv 64) (BoxInt_proj_0 @x1)))
          ((_ int2bv 64) (BoxInt_proj_0 @x1)))))
       ((_ int2bv 64) (BoxInt_proj_0 (BoxInt 63))))))
    :pattern ((FStar.UInt128.carry_bv @x0 @x1))
    :qid equation_FStar.UInt128.carry_bv))
  :named equation_FStar.UInt128.carry_bv))
; Equation for FStar.UInt128.fact0
;;; Fact-ids: Name FStar.UInt128.fact0; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(71,4-71,9); use=FStar.UInt128.fst(71,4-71,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.fact0 @x0 @x1)
     (Prims.eq2
      U_zero
      (FStar.BV.bv_t (BoxInt 64))
      (FStar.UInt128.carry_bv @x0 @x1)
      (BoxBitVec64 ((_ int2bv 64) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((FStar.UInt128.fact0 @x0 @x1))
    :qid equation_FStar.UInt128.fact0))
  :named equation_FStar.UInt128.fact0))
; Equation for FStar.UInt128.fact1
;;; Fact-ids: Name FStar.UInt128.fact1; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(70,4-70,9); use=FStar.UInt128.fst(70,4-70,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.fact1 @x0 @x1)
     (Prims.eq2
      U_zero
      (FStar.BV.bv_t (BoxInt 64))
      (FStar.UInt128.carry_bv @x0 @x1)
      (BoxBitVec64 ((_ int2bv 64) (BoxInt_proj_0 (BoxInt 1))))))
    :pattern ((FStar.UInt128.fact1 @x0 @x1))
    :qid equation_FStar.UInt128.fact1))
  :named equation_FStar.UInt128.fact1))
; haseq for Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88
;;; Fact-ids: Name FStar.UInt128.lem_ult_1; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(74,11-74,54); use=FStar.UInt128.fst(74,11-74,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1))))
    :qid haseqTm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
  :named haseqTm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
; haseq for Tm_refine_a100d202178f112d8791416979bd284b
;;; Fact-ids: Name FStar.UInt128.lem_ult_2; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(81,11-81,60); use=FStar.UInt128.fst(81,11-81,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1))))
    :qid haseqTm_refine_a100d202178f112d8791416979bd284b))
  :named haseqTm_refine_a100d202178f112d8791416979bd284b))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.lem_ult_1; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(74,11-74,54); use=FStar.UInt128.fst(74,11-74,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.UInt128.fst(74,11-74,54); use=FStar.UInt128.fst(74,11-74,54)
      (implies
       ;; def=FStar.UInt128.fst(74,12-74,39); use=FStar.UInt128.fst(74,12-74,39)
       (BoxBool_proj_0
        (BoxBool (bvult ((_ int2bv 64) (BoxInt_proj_0 @x2)) ((_ int2bv 64) (BoxInt_proj_0 @x3)))))
       ;; def=FStar.UInt128.fst(74,44-74,53); use=FStar.UInt128.fst(74,44-74,53)
       (Valid
        ;; def=FStar.UInt128.fst(74,44-74,53); use=FStar.UInt128.fst(74,44-74,53)
        (FStar.UInt128.fact1 @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
  :named refinement_interpretation_Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.lem_ult_2; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(81,11-81,60); use=FStar.UInt128.fst(81,11-81,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a100d202178f112d8791416979bd284b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.UInt128.fst(81,11-81,60); use=FStar.UInt128.fst(81,11-81,60)
      (implies
       (not
        (BoxBool_proj_0
         (BoxBool (bvult ((_ int2bv 64) (BoxInt_proj_0 @x2)) ((_ int2bv 64) (BoxInt_proj_0 @x3))))))
       ;; def=FStar.UInt128.fst(81,50-81,59); use=FStar.UInt128.fst(81,50-81,59)
       (Valid
        ;; def=FStar.UInt128.fst(81,50-81,59); use=FStar.UInt128.fst(81,50-81,59)
        (FStar.UInt128.fact0 @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a100d202178f112d8791416979bd284b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a100d202178f112d8791416979bd284b))
  :named refinement_interpretation_Tm_refine_a100d202178f112d8791416979bd284b))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.lem_ult_1; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(74,11-74,54); use=FStar.UInt128.fst(74,11-74,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
  :named refinement_kinding_Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.lem_ult_2; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(81,11-81,60); use=FStar.UInt128.fst(81,11-81,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a100d202178f112d8791416979bd284b))
  :named refinement_kinding_Tm_refine_a100d202178f112d8791416979bd284b))
; free var typing
;;; Fact-ids: Name FStar.UInt128.carry_bv; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(55,4-55,12); use=FStar.UInt128.fst(55,4-55,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      (HasType @x1 (FStar.UInt.uint_t (BoxInt 64))))
     (HasType (FStar.UInt128.carry_bv @x0 @x1) (FStar.BV.bv_t (BoxInt 64))))
    :pattern ((FStar.UInt128.carry_bv @x0 @x1))
    :qid typing_FStar.UInt128.carry_bv))
  :named typing_FStar.UInt128.carry_bv))
; free var typing
;;; Fact-ids: Name FStar.UInt128.fact0; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(71,4-71,9); use=FStar.UInt128.fst(71,4-71,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      (HasType @x1 (FStar.UInt.uint_t (BoxInt 64))))
     (HasType (FStar.UInt128.fact0 @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt128.fact0 @x0 @x1))
    :qid typing_FStar.UInt128.fact0))
  :named typing_FStar.UInt128.fact0))
; free var typing
;;; Fact-ids: Name FStar.UInt128.fact1; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(70,4-70,9); use=FStar.UInt128.fst(70,4-70,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      (HasType @x1 (FStar.UInt.uint_t (BoxInt 64))))
     (HasType (FStar.UInt128.fact1 @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt128.fact1 @x0 @x1))
    :qid typing_FStar.UInt128.fact1))
  :named typing_FStar.UInt128.fact1))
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



















; Encoding query formula : forall (a: FStar.UInt.uint_t 64) (b: FStar.UInt.uint_t 64).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (match a < b with
;           | true -> FStar.UInt128.fact1 a b
;           | _ -> FStar.UInt128.fact0 a b) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (a < b <==> FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)) ==>
;         (forall (b:
;             Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) ==>
;                 FStar.UInt128.fact1 a b))
;             (any_result:
;             Prims.squash (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) ==>
;                 FStar.UInt128.fact1 a b))
;             (b:
;             Prims.squash (Prims.op_Negation (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)) ==>
;                 FStar.UInt128.fact0 a b))
;             (any_result:
;             Prims.squash (Prims.op_Negation (FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b)) ==>
;                 FStar.UInt128.fact0 a b)).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lem_ult’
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
      (and
       (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
       (HasType @x1 (FStar.UInt.uint_t (BoxInt 64))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(97,4-99,17)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (let ((@lb4 (Prims.op_LessThan @x0 @x1)))
               (ite
                (= @lb4 (BoxBool true))
                ;; def=FStar.UInt128.fst(95,16-95,25); use=FStar.UInt128.fst(97,4-99,17)
                (or
                 label_2
                 ;; def=FStar.UInt128.fst(95,16-95,25); use=FStar.UInt128.fst(97,4-99,17)
                 (Valid
                  ;; def=FStar.UInt128.fst(95,16-95,25); use=FStar.UInt128.fst(97,4-99,17)
                  (FStar.UInt128.fact1 @x0 @x1)))
                ;; def=FStar.UInt128.fst(96,16-96,25); use=FStar.UInt128.fst(97,4-99,17)
                (or
                 label_3
                 ;; def=FStar.UInt128.fst(96,16-96,25); use=FStar.UInt128.fst(97,4-99,17)
                 (Valid
                  ;; def=FStar.UInt128.fst(96,16-96,25); use=FStar.UInt128.fst(97,4-99,17)
                  (FStar.UInt128.fact0 @x0 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(97,4-99,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(97,4-99,17)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(97,4-99,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(97,4-99,17)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(97,4-97,14)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.UInt128.fst(87,19-87,66); use=FStar.UInt128.fst(97,4-97,14)
             (iff
              ;; def=FStar.UInt128.fst(87,19-87,24); use=FStar.UInt128.fst(97,4-97,14)
              (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
              ;; def=FStar.UInt128.fst(87,30-87,66); use=FStar.UInt128.fst(97,4-97,14)
              (BoxBool_proj_0
               (BoxBool
                (bvult ((_ int2bv 64) (BoxInt_proj_0 @x0)) ((_ int2bv 64) (BoxInt_proj_0 @x1)))))))
            ;; def=Prims.fst(381,28-381,49); use=FStar.UInt128.fst(97,4-99,17)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1))
               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(97,4-99,17)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_52e9f2ff4fe5474cf5286356ea08cf88 @x0 @x1))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.UInt128.fst(97,4-99,17)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(97,4-99,17)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 (Tm_refine_a100d202178f112d8791416979bd284b @x0 @x1))
                        ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(97,4-99,17)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(97,4-99,17)
                         (ApplyTT @x2 @x7)))
                       :qid @query.7)))
                    :qid @query.6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.lem_ult, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.logor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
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
(declare-fun FStar.UInt.logor (Term Term Term) Term)
(declare-fun FStar.UInt.logxor (Term Term Term) Term)
(declare-fun FStar.UInt.shift_right (Term Term Term) Term)
(declare-fun FStar.UInt.sub_mod (Term Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun FStar.UInt128.carry_uint64 (Term Term) Term)
(declare-fun FStar.UInt128.constant_time_carry (Term Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.UInt64.logor (Term Term) Term)
(declare-fun FStar.UInt64.logxor (Term Term) Term)
(declare-fun FStar.UInt64.shift_right (Term Term) Term)
(declare-fun FStar.UInt64.sub_mod (Term Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6913af387cf2f30da0961ac60666f00f (Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 (Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_cb95789552ffa46c14f21af13ceaad6b (Term Term) Term)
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
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
; Equation for FStar.BitVector.shift_right_vec
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_right_vec @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x2 @x0)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BitVector.zero_vec @x0)
       (let ((@lb4 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
        (ite
         (= @lb4 (BoxBool true))
         @x1
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.zero_vec @x2)
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Subtraction @x0 @x2))))))))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_right_vec))
  :named equation_FStar.BitVector.shift_right_vec))
; Equation for FStar.BitVector.zero_vec
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.BitVector.zero_vec @x0)
     (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid equation_FStar.BitVector.zero_vec))
  :named equation_FStar.BitVector.zero_vec))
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
; Equation for FStar.UInt.shift_right
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_right @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_right_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_right))
  :named equation_FStar.UInt.shift_right))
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
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for FStar.UInt128.carry_uint64
;;; Fact-ids: Name FStar.UInt128.carry_uint64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(46,4-46,16); use=FStar.UInt128.fst(46,4-46,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.carry_uint64 @x0 @x1)
     (FStar.UInt.shift_right
      (BoxInt 64)
      (FStar.UInt.logxor
       (BoxInt 64)
       @x0
       (FStar.UInt.logor
        (BoxInt 64)
        (FStar.UInt.logxor (BoxInt 64) @x0 @x1)
        (FStar.UInt.logxor (BoxInt 64) (FStar.UInt.sub_mod (BoxInt 64) @x0 @x1) @x1)))
      (BoxInt 63)))
    :pattern ((FStar.UInt128.carry_uint64 @x0 @x1))
    :qid equation_FStar.UInt128.carry_uint64))
  :named equation_FStar.UInt128.carry_uint64))
; Equation for FStar.UInt128.constant_time_carry
;;; Fact-ids: Name FStar.UInt128.constant_time_carry; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(101,4-101,23); use=FStar.UInt128.fst(101,4-101,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.constant_time_carry @x0 @x1)
     (FStar.UInt64.shift_right
      (FStar.UInt64.logxor
       @x0
       (FStar.UInt64.logor
        (FStar.UInt64.logxor @x0 @x1)
        (FStar.UInt64.logxor (FStar.UInt64.sub_mod @x0 @x1) @x1)))
      (FStar.UInt32.uint_to_t (BoxInt 63))))
    :pattern ((FStar.UInt128.constant_time_carry @x0 @x1))
    :qid equation_FStar.UInt128.constant_time_carry))
  :named equation_FStar.UInt128.constant_time_carry))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1))))
    :qid haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
; haseq for Tm_refine_34425c23b534b8a294f8f063dd9faa4b
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1))))
    :qid haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
; haseq for Tm_refine_6913af387cf2f30da0961ac60666f00f
;;; Fact-ids: Name FStar.UInt64.logor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(195,29-195,30); use=FStar.UInt64.fsti(195,29-195,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1))))
    :qid haseqTm_refine_6913af387cf2f30da0961ac60666f00f))
  :named haseqTm_refine_6913af387cf2f30da0961ac60666f00f))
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
; haseq for Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6
;;; Fact-ids: Name FStar.UInt64.logxor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(190,30-190,31); use=FStar.UInt64.fsti(190,30-190,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1))))
    :qid haseqTm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
  :named haseqTm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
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
; haseq for Tm_refine_c0ec47abc53a2509e744dad22ccf8191
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1))))
    :qid haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
; haseq for Tm_refine_cb95789552ffa46c14f21af13ceaad6b
;;; Fact-ids: Name FStar.UInt64.sub_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(132,31-132,32); use=FStar.UInt64.fsti(132,31-132,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x0 @x1))))
    :qid haseqTm_refine_cb95789552ffa46c14f21af13ceaad6b))
  :named haseqTm_refine_cb95789552ffa46c14f21af13ceaad6b))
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
; Lemma: FStar.BitVector.shift_right_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x2)))
     ;; def=FStar.BitVector.fsti(151,21-151,61); use=FStar.BitVector.fsti(151,21-151,61)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_1))
; Lemma: FStar.BitVector.shift_right_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(156,21-156,71); use=FStar.BitVector.fsti(156,21-156,71)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Subtraction @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_2))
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
; Lemma: FStar.UInt.shift_right_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_right_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(570,17-570,48); use=FStar.UInt.fsti(570,17-570,48)
     (=
      (FStar.UInt.shift_right @x0 @x1 @x2)
      (Prims.op_Division @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_right_value_lemma))
  :named lemma_FStar.UInt.shift_right_value_lemma))
; Lemma: FStar.UInt.zero_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(242,33-242,64); use=FStar.UInt.fsti(242,33-242,64)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0))
      (FStar.UInt.zero @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0)))
    :qid lemma_FStar.UInt.zero_from_vec_lemma))
  :named lemma_FStar.UInt.zero_from_vec_lemma))
; Lemma: FStar.UInt.zero_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(238,33-238,82); use=FStar.UInt.fsti(238,33-238,82)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.zero_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1))
    :qid lemma_FStar.UInt.zero_to_vec_lemma))
  :named lemma_FStar.UInt.zero_to_vec_lemma))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(209,21-209,68); use=FStar.UInt64.fsti(209,21-209,68)
      (=
       (FStar.UInt.shift_right (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
;;; Fact-ids: Name FStar.UInt64.logor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(195,29-195,30); use=FStar.UInt64.fsti(195,29-195,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6913af387cf2f30da0961ac60666f00f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(197,21-197,43); use=FStar.UInt64.fsti(197,21-197,43)
      (=
       (FStar.UInt.logor (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6913af387cf2f30da0961ac60666f00f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6913af387cf2f30da0961ac60666f00f))
  :named refinement_interpretation_Tm_refine_6913af387cf2f30da0961ac60666f00f))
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
;;; Fact-ids: Name FStar.UInt64.logxor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(190,30-190,31); use=FStar.UInt64.fsti(190,30-190,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(192,21-192,44); use=FStar.UInt64.fsti(192,21-192,44)
      (=
       (FStar.UInt.logxor (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
  :named refinement_interpretation_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
;;; Fact-ids: Name FStar.UInt64.sub_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(132,31-132,32); use=FStar.UInt64.fsti(132,31-132,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(134,21-134,57); use=FStar.UInt64.fsti(134,21-134,57)
      (=
       (FStar.UInt.sub_mod (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_cb95789552ffa46c14f21af13ceaad6b))
  :named refinement_interpretation_Tm_refine_cb95789552ffa46c14f21af13ceaad6b))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.UInt64.logor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(195,29-195,30); use=FStar.UInt64.fsti(195,29-195,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6913af387cf2f30da0961ac60666f00f))
  :named refinement_kinding_Tm_refine_6913af387cf2f30da0961ac60666f00f))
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
;;; Fact-ids: Name FStar.UInt64.logxor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(190,30-190,31); use=FStar.UInt64.fsti(190,30-190,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
  :named refinement_kinding_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
;;; Fact-ids: Name FStar.UInt64.sub_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(132,31-132,32); use=FStar.UInt64.fsti(132,31-132,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cb95789552ffa46c14f21af13ceaad6b))
  :named refinement_kinding_Tm_refine_cb95789552ffa46c14f21af13ceaad6b))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_right_vec))
  :named typing_FStar.BitVector.shift_right_vec))
; free var typing
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.zero_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid typing_FStar.BitVector.zero_vec))
  :named typing_FStar.BitVector.zero_vec))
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
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_right @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_right))
  :named typing_FStar.UInt.shift_right))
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
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name FStar.UInt128.carry_uint64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(46,4-46,16); use=FStar.UInt128.fst(46,4-46,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
      (HasType @x1 (FStar.UInt.uint_t (BoxInt 64))))
     (HasType (FStar.UInt128.carry_uint64 @x0 @x1) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt128.carry_uint64 @x0 @x1))
    :qid typing_FStar.UInt128.carry_uint64))
  :named typing_FStar.UInt128.carry_uint64))
; free var typing
;;; Fact-ids: Name FStar.UInt128.constant_time_carry; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(101,4-101,23); use=FStar.UInt128.fst(101,4-101,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.constant_time_carry @x0 @x1) (FStar.UInt64.t Dummy_value)))
    :pattern ((FStar.UInt128.constant_time_carry @x0 @x1))
    :qid typing_FStar.UInt128.constant_time_carry))
  :named typing_FStar.UInt128.constant_time_carry))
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
;;; Fact-ids: Name FStar.UInt64.logor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(195,4-195,9); use=FStar.UInt64.fsti(195,4-195,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.logor @x0 @x1) (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1)))
    :pattern ((FStar.UInt64.logor @x0 @x1))
    :qid typing_FStar.UInt64.logor))
  :named typing_FStar.UInt64.logor))
; free var typing
;;; Fact-ids: Name FStar.UInt64.logxor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(190,4-190,10); use=FStar.UInt64.fsti(190,4-190,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.logxor @x0 @x1) (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1)))
    :pattern ((FStar.UInt64.logxor @x0 @x1))
    :qid typing_FStar.UInt64.logxor))
  :named typing_FStar.UInt64.logxor))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,4-207,15); use=FStar.UInt64.fsti(207,4-207,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt64.fsti(208,12-208,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType
      (FStar.UInt64.shift_right @x0 @x1)
      (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
    :pattern ((FStar.UInt64.shift_right @x0 @x1))
    :qid typing_FStar.UInt64.shift_right))
  :named typing_FStar.UInt64.shift_right))
; free var typing
;;; Fact-ids: Name FStar.UInt64.sub_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(132,4-132,11); use=FStar.UInt64.fsti(132,4-132,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.sub_mod @x0 @x1) (Tm_refine_cb95789552ffa46c14f21af13ceaad6b @x0 @x1)))
    :pattern ((FStar.UInt64.sub_mod @x0 @x1))
    :qid typing_FStar.UInt64.sub_mod))
  :named typing_FStar.UInt64.sub_mod))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
; Encoding query formula : forall (a: FStar.UInt64.t) (b: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v (FStar.UInt128.constant_time_carry a b) ==
;         FStar.UInt128.carry_uint64 (FStar.UInt64.v a) (FStar.UInt64.v b) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let carry_uint64_equiv’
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
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(110,4-110,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(109,10-109,79); use=FStar.UInt128.fst(110,4-110,6)
              (or
               label_2
               ;; def=FStar.UInt128.fst(109,10-109,79); use=FStar.UInt128.fst(110,4-110,6)
               (=
                (FStar.UInt64.v (FStar.UInt128.constant_time_carry @x0 @x1))
                (FStar.UInt128.carry_uint64 (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(110,4-110,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(110,4-110,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(110,4-110,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(110,4-110,6)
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

; QUERY ID: (FStar.UInt128.carry_uint64_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun FStar.UInt128.Mkuint128 (Term Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@high (Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@low (Term) Term)
; Constructor
(declare-fun FStar.UInt128.uint128 () Term)
; Discriminator definition
(define-fun is-FStar.UInt128.Mkuint128 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 229)
  (=
   __@x0
   (FStar.UInt128.Mkuint128
    (FStar.UInt128.Mkuint128_@low __@x0)
    (FStar.UInt128.Mkuint128_@high __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 229 (Term_constr_id (FStar.UInt128.Mkuint128 @x0 @x1)))
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid constructor_distinct_FStar.UInt128.Mkuint128))
  :named constructor_distinct_FStar.UInt128.Mkuint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (= 223 (Term_constr_id FStar.UInt128.uint128)) :named constructor_distinct_FStar.UInt128.uint128))
; data constructor typing elim
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_elim_FStar.UInt128.Mkuint128))
  :named data_elim_FStar.UInt128.Mkuint128))
; data constructor typing intro
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value)))
     (HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :pattern ((HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_typing_intro_FStar.UInt128.Mkuint128@tok))
  :named data_typing_intro_FStar.UInt128.Mkuint128@tok))
; inversion axiom
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt128.uint128) (is-FStar.UInt128.Mkuint128 @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt128.uint128))
    :qid fuel_guarded_inversion_FStar.UInt128.uint128))
  :named fuel_guarded_inversion_FStar.UInt128.uint128))
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (HasType FStar.UInt128.uint128 (Tm_type U_zero)) :named kinding_FStar.UInt128.uint128@tok))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@high (FStar.UInt128.Mkuint128 @x0 @x1)) @x1)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@high))
  :named projection_inverse_FStar.UInt128.Mkuint128_@high))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@low (FStar.UInt128.Mkuint128 @x0 @x1)) @x0)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@low))
  :named projection_inverse_FStar.UInt128.Mkuint128_@low))
; subterm ordering
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.UInt128.Mkuint128 @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.UInt128.Mkuint128 @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid subterm_ordering_FStar.UInt128.Mkuint128))
  :named subterm_ordering_FStar.UInt128.Mkuint128))
(push) ;; push{3
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq FStar.UInt128.uint128 ==>
; (forall (low: FStar.UInt64.t) (high: FStar.UInt64.t).
;     Prims.hasEq FStar.UInt64.t /\ Prims.hasEq FStar.UInt64.t)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.UInt128.uint128’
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
   (implies
    ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
    (Valid
     ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
     (Prims.hasEq U_zero FStar.UInt128.uint128))
    ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
       ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
       (and
        ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,29-114,34)
        (or
         label_1
         ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
         (Valid
          ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
          (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
        ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,42-114,47)
        (or
         label_2
         ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
         (Valid
          ;; def=FStar.UInt128.fst(114,0-114,49); use=FStar.UInt128.fst(114,0-114,49)
          (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))))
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

; QUERY ID: (FStar.UInt128.uint128, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun FStar.UInt128.Mkuint128 (Term Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@high (Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@low (Term) Term)
; Constructor
(declare-fun FStar.UInt128.uint128 () Term)
; Discriminator definition
(define-fun is-FStar.UInt128.Mkuint128 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 239)
  (=
   __@x0
   (FStar.UInt128.Mkuint128
    (FStar.UInt128.Mkuint128_@low __@x0)
    (FStar.UInt128.Mkuint128_@high __@x0)))))
; Assumption: FStar.UInt128.uint128__uu___haseq
;;; Fact-ids: Name FStar.UInt128.uint128__uu___haseq; Namespace FStar.UInt128
(assert
 (! (Valid (Prims.hasEq U_zero FStar.UInt128.uint128))
  :named assumption_FStar.UInt128.uint128__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 239 (Term_constr_id (FStar.UInt128.Mkuint128 @x0 @x1)))
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid constructor_distinct_FStar.UInt128.Mkuint128))
  :named constructor_distinct_FStar.UInt128.Mkuint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (= 233 (Term_constr_id FStar.UInt128.uint128)) :named constructor_distinct_FStar.UInt128.uint128))
; data constructor typing elim
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_elim_FStar.UInt128.Mkuint128))
  :named data_elim_FStar.UInt128.Mkuint128))
; data constructor typing intro
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value)))
     (HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :pattern ((HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_typing_intro_FStar.UInt128.Mkuint128@tok))
  :named data_typing_intro_FStar.UInt128.Mkuint128@tok))
; inversion axiom
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt128.uint128) (is-FStar.UInt128.Mkuint128 @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt128.uint128))
    :qid fuel_guarded_inversion_FStar.UInt128.uint128))
  :named fuel_guarded_inversion_FStar.UInt128.uint128))
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (HasType FStar.UInt128.uint128 (Tm_type U_zero)) :named kinding_FStar.UInt128.uint128@tok))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@high (FStar.UInt128.Mkuint128 @x0 @x1)) @x1)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@high))
  :named projection_inverse_FStar.UInt128.Mkuint128_@high))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@low (FStar.UInt128.Mkuint128 @x0 @x1)) @x0)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@low))
  :named projection_inverse_FStar.UInt128.Mkuint128_@low))
; subterm ordering
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.UInt128.Mkuint128 @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.UInt128.Mkuint128 @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid subterm_ordering_FStar.UInt128.Mkuint128))
  :named subterm_ordering_FStar.UInt128.Mkuint128))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq FStar.UInt128.uint128
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let t’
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
   ;; def=FStar.UInt128.fsti(26,16-26,23); use=FStar.UInt128.fst(116,8-116,15)
   (or
    label_1
    ;; def=FStar.UInt128.fsti(26,16-26,23); use=FStar.UInt128.fst(116,8-116,15)
    (Valid
     ;; def=FStar.UInt128.fsti(26,16-26,23); use=FStar.UInt128.fst(116,8-116,15)
     (Prims.hasEq U_zero FStar.UInt128.uint128))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.ambient (Universe Term Term) Term)
(declare-fun FStar.UInt128.n (Dummy_sort) Term)
(declare-fun FStar.UInt128.t (Dummy_sort) Term)
(declare-fun FStar.UInt128.uu___0 () Term)
(declare-fun FStar.UInt128.uu___1 () Term)
; Equation for FStar.UInt128.n
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
     (FStar.UInt128.n @u0)
     (BoxInt 128))
    :pattern
     (;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
      (FStar.UInt128.n @u0))
    :qid equation_FStar.UInt128.n))
  :named equation_FStar.UInt128.n))
; Equation for FStar.UInt128.t
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
     (FStar.UInt128.t @u0)
     FStar.UInt128.uint128)
    :pattern
     (;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
      (FStar.UInt128.t @u0))
    :qid equation_FStar.UInt128.t))
  :named equation_FStar.UInt128.t))
; Equation for FStar.UInt128.uu___0
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___0 Tm_unit) :named equation_FStar.UInt128.uu___0))
; Equation for FStar.UInt128.uu___1
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___1 Tm_unit) :named equation_FStar.UInt128.uu___1))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___0))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ambient; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(144,4-144,11); use=FStar.Pervasives.fsti(144,4-144,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Pervasives.ambient @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Pervasives.ambient @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.ambient))
  :named typing_FStar.Pervasives.ambient))
; free var typing
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.n @u0) Prims.int)
    :pattern ((FStar.UInt128.n @u0))
    :qid typing_FStar.UInt128.n))
  :named typing_FStar.UInt128.n))
; free var typing
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.t @u0) Tm_refine_9d6af3f3535473623f7aec2f0501897f)
    :pattern ((FStar.UInt128.t @u0))
    :qid typing_FStar.UInt128.t))
  :named typing_FStar.UInt128.t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named typing_FStar.UInt128.uu___0))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named typing_FStar.UInt128.uu___1))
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
; Encoding query formula : forall (x: FStar.UInt128.t).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *)
;   FStar.UInt128.n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.v’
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
   ;; def=FStar.UInt128.fsti(29,0-29,28); use=FStar.UInt128.fsti(29,0-29,28)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt128.t Dummy_value))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(29,26-29,27)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(29,26-29,27)
       (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.__proj__Mkuint128__item__high (Term) Term)
(declare-fun FStar.UInt128.__proj__Mkuint128__item__low (Term) Term)
; Projector equation
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,36-114,40); use=FStar.UInt128.fst(114,36-114,40)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.__proj__Mkuint128__item__high @x0) (FStar.UInt128.Mkuint128_@high @x0))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__high @x0))
    :qid proj_equation_FStar.UInt128.Mkuint128_@high))
  :named proj_equation_FStar.UInt128.Mkuint128_@high))
; Projector equation
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,24-114,27); use=FStar.UInt128.fst(114,24-114,27)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.__proj__Mkuint128__item__low @x0) (FStar.UInt128.Mkuint128_@low @x0))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__low @x0))
    :qid proj_equation_FStar.UInt128.Mkuint128_@low))
  :named proj_equation_FStar.UInt128.Mkuint128_@low))
; free var typing
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,36-114,40); use=FStar.UInt128.fst(114,36-114,40)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt128.uint128)
     (HasType (FStar.UInt128.__proj__Mkuint128__item__high @x0) (FStar.UInt64.t Dummy_value)))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__high @x0))
    :qid typing_FStar.UInt128.__proj__Mkuint128__item__high))
  :named typing_FStar.UInt128.__proj__Mkuint128__item__high))
; free var typing
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,24-114,27); use=FStar.UInt128.fst(114,24-114,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt128.uint128)
     (HasType (FStar.UInt128.__proj__Mkuint128__item__low @x0) (FStar.UInt64.t Dummy_value)))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__low @x0))
    :qid typing_FStar.UInt128.__proj__Mkuint128__item__low))
  :named typing_FStar.UInt128.__proj__Mkuint128__item__low))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size (FStar.UInt64.v x.low + FStar.UInt64.v x.high * Prims.pow2 64) FStar.UInt128.n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let v’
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
      (HasType @x0 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(122,10-122,50)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(122,10-122,50)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(122,10-122,50)
        (FStar.UInt.size
         (Prims.op_Addition
          (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
          (Prims.op_Star
           (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
           (Prims.pow2 (BoxInt 64))))
         (FStar.UInt128.n Dummy_value)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.v, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(124,20-124,34); use=FStar.UInt128.fst(124,20-124,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(124,27-124,32)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
    :qid refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
  :named refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; haseq for Tm_refine_afd51579b90d50ea23e03b743a1fa001
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_afd51579b90d50ea23e03b743a1fa001))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_afd51579b90d50ea23e03b743a1fa001))


; Encoding query formula : forall (x: Prims.nat) (k: Prims.nat{k > 0}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (k >= 0 /\ k > 0 ==> k <> 0) /\
;       (forall (any_result: k: Prims.nat{k > 0}).
;           k == any_result ==>
;           (forall (any_result: Prims.int).
;               x / k == any_result ==>
;               (forall (any_result: Prims.int).
;                   x / k * k == any_result ==> k >= 0 /\ k > 0 ==> k <> 0)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). x / k * k + x % k == x ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_mod’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(124,70-124,72); use=FStar.UInt128.fst(124,70-124,72)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(124,70-124,72)
          (and
           (implies
            ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(124,70-124,72)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(124,70-124,72)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(124,70-124,72)
             (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(124,48-124,49)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(124,70-124,72)
             (not (= @x1 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(124,70-124,72)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
               ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(124,70-124,72)
               (= @x1 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(124,70-124,72)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.int)
                  ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(124,70-124,72)
                  (= (Prims.op_Division @x0 @x1) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(124,70-124,72)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(124,70-124,72)
                     (= (Prims.op_Star (Prims.op_Division @x0 @x1) @x1) @x5)
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(124,70-124,72)
                     (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(124,70-124,72)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(124,60-124,61)
                    (or
                     label_2
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(124,70-124,72)
                     (not (= @x1 (BoxInt 0)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(124,70-124,72)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(124,70-124,72)
               (or
                label_4
                ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(124,70-124,72)
                (=
                 (Prims.op_Addition
                  (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)
                  (Prims.op_Modulus @x0 @x1))
                 @x0)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(124,70-124,72)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(124,70-124,72)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(124,70-124,72)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(124,70-124,72)
                (ApplyTT @x2 @x3)))
             :qid @query.6)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x2 @x3)))
            :qid @query.7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.div_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : FStar.UInt128.n >= 0 /\
; (forall (x: FStar.UInt.uint_t FStar.UInt128.n) (y: FStar.UInt128.t).
;     (* - Could not prove post-condition *)
;     FStar.UInt128.n >= 0 /\
;     (forall (any_result: Prims.int).
;         FStar.UInt128.n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t FStar.UInt128.n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.uint_to_t’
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
   ;; def=FStar.UInt128.fsti(32,0-34,30); use=FStar.UInt128.fsti(32,0-34,30)
   (and
    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(32,24-32,25)
    (or
     label_1
     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(32,24-32,25)
     (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
    ;; def=FStar.UInt128.fsti(32,0-34,30); use=FStar.UInt128.fsti(32,0-34,30)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)))
        (HasType @x1 (FStar.UInt128.t Dummy_value)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(32,17-32,35)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(34,21-34,22)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(32,17-32,35)
         (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(32,17-32,35)
        (forall ((@x2 Term))
         (! (implies
           (and
            (HasType @x2 Prims.int)
            ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(32,17-32,35)
            (= (FStar.UInt128.n Dummy_value) @x2))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(32,17-32,35)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt128.fsti(32,17-32,35)
               (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x3))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fsti(34,21-34,22)
              (or
               label_3
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fsti(32,17-32,35)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fsti(32,17-32,35)
                (Prims.hasEq U_zero (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))))
             :qid @query.2)))
          :qid @query.1))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.uint_to_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.v (Term) Term)
; Equation for FStar.UInt128.v
;;; Fact-ids: Name FStar.UInt128.v; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(122,4-122,5); use=FStar.UInt128.fst(122,4-122,5)
  (forall ((@x0 Term))
   (! (=
     (FStar.UInt128.v @x0)
     (Prims.op_Addition
      (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
      (Prims.op_Star
       (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
       (Prims.pow2 (BoxInt 64)))))
    :pattern ((FStar.UInt128.v @x0))
    :qid equation_FStar.UInt128.v))
  :named equation_FStar.UInt128.v))
; free var typing
;;; Fact-ids: Name FStar.UInt128.v; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(122,4-122,5); use=FStar.UInt128.fst(122,4-122,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt128.t Dummy_value))
     (HasType (FStar.UInt128.v @x0) (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))
    :pattern ((FStar.UInt128.v @x0))
    :qid typing_FStar.UInt128.v))
  :named typing_FStar.UInt128.v))
(push) ;; push{1
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(124,20-124,34); use=FStar.UInt128.fst(127,4-127,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(127,4-127,11)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
    :qid refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
  :named refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; haseq for Tm_refine_afd51579b90d50ea23e03b743a1fa001
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_afd51579b90d50ea23e03b743a1fa001))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_afd51579b90d50ea23e03b743a1fa001))
; Encoding query formula : forall (x: FStar.UInt.uint_t FStar.UInt128.n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.UInt128.t).
;     (forall (pure_result: FStar.UInt128.t). FStar.UInt128.v pure_result = x ==> p pure_result) ==>
;     (FStar.UInt.size x FStar.UInt128.n ==> x >= 0) /\
;     (forall (any_result: FStar.UInt.uint_t FStar.UInt128.n).
;         x == any_result ==>
;         (Prims.pow2 64 > 0 ==> Prims.pow2 64 >= 0 /\ Prims.pow2 64 > 0) /\
;         (forall (return_val: k: Prims.nat{k > 0}).
;             return_val == Prims.pow2 64 ==>
;             (forall (pure_result: Prims.unit).
;                 x / Prims.pow2 64 * Prims.pow2 64 + x % Prims.pow2 64 == x ==>
;                 (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;                 (forall (return_val: Prims.nonzero).
;                     return_val == Prims.pow2 64 ==>
;                     (forall (any_result: Prims.int).
;                         x % Prims.pow2 64 == any_result ==>
;                         FStar.UInt.size (x % Prims.pow2 64) 64 /\
;                         (forall (return_val: FStar.UInt.uint_t 64).
;                             return_val == x % Prims.pow2 64 ==>
;                             x % Prims.pow2 64 == return_val ==>
;                             (forall (pure_result: FStar.UInt64.t).
;                                 FStar.UInt64.v pure_result = x % Prims.pow2 64 ==>
;                                 FStar.UInt64.uint_to_t (x % Prims.pow2 64) == pure_result ==>
;                                 (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;                                 (forall (return_val: Prims.nonzero).
;                                     return_val == Prims.pow2 64 ==>
;                                     (forall (any_result: Prims.int).
;                                         x / Prims.pow2 64 == any_result ==>
;                                         FStar.UInt.size (x / Prims.pow2 64) 64 /\
;                                         (forall (return_val: FStar.UInt.uint_t 64).
;                                             return_val == x / Prims.pow2 64 ==>
;                                             x / Prims.pow2 64 == return_val ==>
;                                             (forall (pure_result: FStar.UInt64.t).
;                                                 FStar.UInt64.v pure_result = x / Prims.pow2 64 ==>
;                                                 FStar.UInt64.uint_to_t (x / Prims.pow2 64) ==
;                                                 pure_result ==>
;                                                 (forall (any_result: FStar.UInt128.uint128).
;                                                     any_result ==
;                                                     FStar.UInt128.Mkuint128
;                                                       (FStar.UInt64.uint_to_t (x % Prims.pow2 64))
;                                                       (FStar.UInt64.uint_to_t (x / Prims.pow2 64)) ==>
;                                                     (forall (return_val: FStar.UInt128.t).
;                                                         return_val == any_result ==> p return_val)))
;                                         ))))))))))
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
      (HasType @x0 (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(127,4-129,45)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 (FStar.UInt128.t Dummy_value)))
              ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(127,4-129,45)
              (or
               label_2
               ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(127,4-129,45)
               (= (FStar.UInt128.v @x2) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(127,4-129,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(127,4-129,45)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(127,4-129,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(127,4-129,45)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(127,12-127,13)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(127,12-127,13)
            (FStar.UInt.size @x0 (FStar.UInt128.n Dummy_value)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(127,12-127,13)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(127,12-127,13)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(127,4-129,45)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)))
              ;; def=FStar.UInt128.fst(124,13-126,15); use=FStar.UInt128.fst(127,4-129,45)
              (= @x0 @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(127,14-127,23)
               (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(127,14-127,23)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(127,14-127,23)
                (or
                 label_4
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(127,14-127,23)
                 (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(127,14-127,23)
                (or
                 label_5
                 ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(127,14-127,23)
                 (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(127,4-129,45)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(127,4-129,45)
                  (= @x3 (Prims.pow2 (BoxInt 64))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(127,4-127,11)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(127,4-127,11)
                     (=
                      (Prims.op_Addition
                       (Prims.op_Star
                        (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64)))
                        (Prims.pow2 (BoxInt 64)))
                       (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))))
                      @x0))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(128,31-128,40)
                      (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(128,31-128,40)
                      (or
                       label_6
                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(128,31-128,40)
                       (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(127,4-129,45)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.nonzero)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(127,4-129,45)
                         (= @x5 (Prims.pow2 (BoxInt 64))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(127,4-129,45)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.int)
                            ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.UInt128.fst(128,16-128,41)
                            (= (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))) @x6))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
                           (and
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(128,26-128,41)
                            (or
                             label_7
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(128,26-128,41)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(128,26-128,41)
                              (FStar.UInt.size
                               (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64)))
                               (BoxInt 64))))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(127,4-129,45)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (FStar.UInt.uint_t (BoxInt 64)))
                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(127,4-129,45)
                                (= @x7 (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))))
                                ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.UInt128.fst(127,4-129,45)
                                (= (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))) @x7))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(128,16-128,25)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 (FStar.UInt64.t Dummy_value))
                                   ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt128.fst(128,16-128,25)
                                   (=
                                    (FStar.UInt64.v @x8)
                                    (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))))
                                   ;; def=FStar.UInt128.fst(114,24-128,41); use=FStar.UInt128.fst(127,4-129,45)
                                   (=
                                    (FStar.UInt64.uint_to_t
                                     (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))))
                                    @x8))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
                                  (and
                                   (implies
                                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(129,32-129,41)
                                    (>
                                     (BoxInt_proj_0 (Prims.pow2 (BoxInt 64)))
                                     (BoxInt_proj_0 (BoxInt 0)))
                                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(129,32-129,41)
                                    (or
                                     label_8
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(129,32-129,41)
                                     (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(127,4-129,45)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.nonzero)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(127,4-129,45)
                                       (= @x9 (Prims.pow2 (BoxInt 64))))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(127,4-129,45)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Prims.int)
                                          ;; def=FStar.UInt64.fsti(57,17-57,25); use=FStar.UInt128.fst(129,17-129,42)
                                          (= (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64))) @x10))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(127,4-129,45)
                                         (and
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(129,27-129,42)
                                          (or
                                           label_9
                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(129,27-129,42)
                                           (Valid
                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(129,27-129,42)
                                            (FStar.UInt.size
                                             (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64)))
                                             (BoxInt 64))))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(127,4-129,45)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 (FStar.UInt.uint_t (BoxInt 64)))
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(127,4-129,45)
                                              (=
                                               @x11
                                               (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64))))
                                              ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.UInt128.fst(127,4-129,45)
                                              (=
                                               (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64)))
                                               @x11))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(129,17-129,26)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x12 (FStar.UInt64.t Dummy_value))
                                                 ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt128.fst(129,17-129,26)
                                                 (=
                                                  (FStar.UInt64.v @x12)
                                                  (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64))))
                                                 ;; def=FStar.UInt128.fst(114,36-129,42); use=FStar.UInt128.fst(127,4-129,45)
                                                 (=
                                                  (FStar.UInt64.uint_to_t
                                                   (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64))))
                                                  @x12))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(127,4-129,45)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x13 FStar.UInt128.uint128)
                                                    ;; def=FStar.UInt128.fst(127,4-129,45); use=FStar.UInt128.fst(127,4-129,45)
                                                    (=
                                                     @x13
                                                     (FStar.UInt128.Mkuint128
                                                      (FStar.UInt64.uint_to_t
                                                       (Prims.op_Modulus
                                                        @x0
                                                        (Prims.pow2 (BoxInt 64))))
                                                      (FStar.UInt64.uint_to_t
                                                       (Prims.op_Division
                                                        @x0
                                                        (Prims.pow2 (BoxInt 64)))))))
                                                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                   (forall ((@x14 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x14 (FStar.UInt128.t Dummy_value))
                                                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                       (= @x14 @x13))
                                                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                      (Valid
                                                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                       (ApplyTT @x1 @x14)))
                                                     :qid @query.15)))
                                                  :qid @query.14)))
                                               :qid @query.13)))
                                            :qid @query.12))))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 :qid @query.9)))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.UInt128.uint_to_t, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : FStar.UInt128.n >= 0
; Context: While encoding a query
; While checking for top-level effects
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
   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(126,4-126,13)
   (or
    label_1
    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(127,4-129,45)
    (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.uint_to_t, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x1: FStar.UInt128.t) (x2: FStar.UInt128.t).
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;           (forall (any_result: Prims.prop).
;               FStar.UInt128.v x1 == FStar.UInt128.v x2 == any_result ==> FStar.UInt128.n >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.v_inj’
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
   ;; def=FStar.UInt128.fsti(36,0-36,74); use=FStar.UInt128.fsti(36,0-36,74)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(36,18-36,74)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(36,39-36,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(36,39-36,40)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(36,18-36,74)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(36,18-36,74)
           (= (FStar.UInt128.n Dummy_value) @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(36,18-36,74)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fsti(36,18-36,74)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(36,18-36,74)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.prop)
                 ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.UInt128.fsti(36,18-36,74)
                 (=
                  (Prims.eq2
                   U_zero
                   (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))
                   (FStar.UInt128.v @x0)
                   (FStar.UInt128.v @x1))
                  @x4))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(36,22-36,27)
                (or
                 label_2
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(36,63-36,73)
                 (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.v_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.uint_to_t (Term) Term)
(declare-fun Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 (Term) Term)
; Equation for FStar.UInt128.uint_to_t
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(126,4-126,13); use=FStar.UInt128.fst(126,4-126,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.UInt128.uint_to_t @x0)
     (FStar.UInt128.Mkuint128
      (FStar.UInt64.uint_to_t (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 64))))
      (FStar.UInt64.uint_to_t (Prims.op_Division @x0 (Prims.pow2 (BoxInt 64))))))
    :pattern ((FStar.UInt128.uint_to_t @x0))
    :qid equation_FStar.UInt128.uint_to_t))
  :named equation_FStar.UInt128.uint_to_t))
; haseq for Tm_refine_5e8afe5488805949b2c6333b5c9e0e16
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fst(126,4-126,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0))))
    :qid haseqTm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named haseqTm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fst(126,4-126,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(126,4-126,13)
      (= (FStar.UInt128.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x2)))
    :qid refinement_interpretation_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named refinement_interpretation_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fst(126,4-126,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named refinement_kinding_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(126,4-126,13); use=FStar.UInt128.fst(126,4-126,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)))
     (HasType (FStar.UInt128.uint_to_t @x0) (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0)))
    :pattern ((FStar.UInt128.uint_to_t @x0))
    :qid typing_FStar.UInt128.uint_to_t))
  :named typing_FStar.UInt128.uint_to_t))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x1: FStar.UInt128.t) (x2: FStar.UInt128.t).
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;           (forall (any_result: Prims.prop).
;               FStar.UInt128.v x1 == FStar.UInt128.v x2 == any_result ==> FStar.UInt128.n >= 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.UInt128.v x1 == FStar.UInt128.v x2 /\
;       (forall (pure_result: Prims.unit). x1 == x2 ==> p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt128.v x1 ==>
;           FStar.UInt128.uint_to_t (FStar.UInt128.v x1) == pure_result ==>
;           (forall (pure_result: FStar.UInt128.t).
;               FStar.UInt128.v pure_result = FStar.UInt128.v x2 ==>
;               FStar.UInt128.uint_to_t (FStar.UInt128.v x2) == pure_result ==>
;               (forall (any_result: Prims.prop).
;                   FStar.UInt128.uint_to_t (FStar.UInt128.v x1) ==
;                   FStar.UInt128.uint_to_t (FStar.UInt128.v x2) ==
;                   any_result ==>
;                   FStar.UInt128.uint_to_t (FStar.UInt128.v x1) ==
;                   FStar.UInt128.uint_to_t (FStar.UInt128.v x2) /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.UInt128.uint_to_t (FStar.UInt128.v x1) ==
;                       FStar.UInt128.uint_to_t (FStar.UInt128.v x2) ==>
;                       (forall (pure_result: FStar.UInt128.t).
;                           FStar.UInt128.v pure_result = FStar.UInt128.v x1 ==>
;                           FStar.UInt128.uint_to_t (FStar.UInt128.v x1) == pure_result ==>
;                           (forall (any_result: Prims.prop).
;                               FStar.UInt128.uint_to_t (FStar.UInt128.v x1) == x1 == any_result ==>
;                               FStar.UInt128.uint_to_t (FStar.UInt128.v x1) == x1 /\
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt128.uint_to_t (FStar.UInt128.v x1) == x1 ==>
;                                   (forall (pure_result: FStar.UInt128.t).
;                                       FStar.UInt128.v pure_result = FStar.UInt128.v x2 ==>
;                                       FStar.UInt128.uint_to_t (FStar.UInt128.v x2) == pure_result ==>
;                                       (forall (any_result: Prims.prop).
;                                           FStar.UInt128.uint_to_t (FStar.UInt128.v x2) == x2 ==
;                                           any_result ==>
;                                           FStar.UInt128.uint_to_t (FStar.UInt128.v x2) == x2 /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.UInt128.uint_to_t (FStar.UInt128.v x2) == x2 ==>
;                                               (forall (any_result: Prims.unit). p any_result))))))))
;               ))))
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
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(131,39-131,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(133,1-136,3)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fst(133,1-136,3)
           (= (FStar.UInt128.n Dummy_value) @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fst(133,1-136,3)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.prop)
                 ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.UInt128.fst(133,1-136,3)
                 (=
                  (Prims.eq2
                   U_zero
                   (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))
                   (FStar.UInt128.v @x0)
                   (FStar.UInt128.v @x1))
                  @x4))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(131,22-131,27)
                (or
                 label_2
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(133,1-136,3)
                 (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.UInt128.fst(131,38-131,52); use=FStar.UInt128.fst(133,1-136,3)
           (= (FStar.UInt128.v @x0) (FStar.UInt128.v @x1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(133,1-136,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(132,37-132,45); use=FStar.UInt128.fst(133,1-136,3)
               (or
                label_4
                ;; def=FStar.UInt128.fst(132,37-132,45); use=FStar.UInt128.fst(133,1-136,3)
                (= @x0 @x1)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(133,1-136,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(133,1-136,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(133,1-136,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(133,1-136,3)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(133,9-133,18)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(133,9-133,18)
              (= (FStar.UInt128.v @x3) (FStar.UInt128.v @x0))
              ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(133,1-136,3)
              (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0)) @x3))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(133,29-133,38)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt128.t Dummy_value))
                 ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(133,29-133,38)
                 (= (FStar.UInt128.v @x4) (FStar.UInt128.v @x1))
                 ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(133,1-136,3)
                 (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1)) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.prop)
                    ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(133,1-136,3)
                    (=
                     (Prims.eq2
                      U_zero
                      (FStar.UInt128.t Dummy_value)
                      (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0))
                      (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1)))
                     @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(133,1-133,7)
                   (and
                    ;; def=FStar.UInt128.fst(133,8-133,46); use=FStar.UInt128.fst(133,1-133,7)
                    (or
                     label_5
                     ;; def=FStar.UInt128.fst(133,8-133,46); use=FStar.UInt128.fst(133,1-133,7)
                     (=
                      (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0))
                      (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(133,1-133,7)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.UInt128.fst(133,8-133,46); use=FStar.UInt128.fst(133,1-133,7)
                        (=
                         (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0))
                         (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(134,9-134,18)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 (FStar.UInt128.t Dummy_value))
                           ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(134,9-134,18)
                           (= (FStar.UInt128.v @x7) (FStar.UInt128.v @x0))
                           ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(133,1-136,3)
                           (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0)) @x7))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.prop)
                              ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(133,1-136,3)
                              (=
                               (Prims.eq2
                                U_zero
                                (FStar.UInt128.t Dummy_value)
                                (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0))
                                @x0)
                               @x8))
                             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(134,1-134,7)
                             (and
                              ;; def=FStar.UInt128.fst(134,8-134,32); use=FStar.UInt128.fst(134,1-134,7)
                              (or
                               label_6
                               ;; def=FStar.UInt128.fst(134,8-134,32); use=FStar.UInt128.fst(134,1-134,7)
                               (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0)) @x0))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(134,1-134,7)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.unit)
                                  ;; def=FStar.UInt128.fst(134,8-134,32); use=FStar.UInt128.fst(134,1-134,7)
                                  (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x0)) @x0))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(135,9-135,18)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 (FStar.UInt128.t Dummy_value))
                                     ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fst(135,9-135,18)
                                     (= (FStar.UInt128.v @x10) (FStar.UInt128.v @x1))
                                     ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(133,1-136,3)
                                     (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1)) @x10))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.prop)
                                        ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(133,1-136,3)
                                        (=
                                         (Prims.eq2
                                          U_zero
                                          (FStar.UInt128.t Dummy_value)
                                          (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1))
                                          @x1)
                                         @x11))
                                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(135,1-135,7)
                                       (and
                                        ;; def=FStar.UInt128.fst(135,8-135,32); use=FStar.UInt128.fst(135,1-135,7)
                                        (or
                                         label_7
                                         ;; def=FStar.UInt128.fst(135,8-135,32); use=FStar.UInt128.fst(135,1-135,7)
                                         (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1)) @x1))
                                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(135,1-135,7)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType @x12 Prims.unit)
                                            ;; def=FStar.UInt128.fst(135,8-135,32); use=FStar.UInt128.fst(135,1-135,7)
                                            (= (FStar.UInt128.uint_to_t (FStar.UInt128.v @x1)) @x1))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(133,1-136,3)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (HasType @x13 Prims.unit)
                                              ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(133,1-136,3)
                                              (Valid
                                               ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(133,1-136,3)
                                               (ApplyTT @x2 @x13)))
                                             :qid @query.16)))
                                          :qid @query.15))))
                                      :qid @query.14)))
                                   :qid @query.13)))
                                :qid @query.12))))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9))))
                  :qid @query.8)))
               :qid @query.7)))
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

; QUERY ID: (FStar.UInt128.v_inj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv2int (Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bv2int; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(70,4-70,10); use=FStar.BV.fsti(70,4-70,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bv2int @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.BV.bv2int @x0 @x1))
    :qid typing_FStar.BV.bv2int))
  :named typing_FStar.BV.bv2int))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(141,20-141,26); use=FStar.UInt128.fst(143,4-143,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(141,20-141,26); use=FStar.UInt128.fst(143,4-143,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.UInt128.fst(141,20-141,26); use=FStar.UInt128.fst(143,4-143,6)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(141,20-141,26); use=FStar.UInt128.fst(143,4-143,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.eqtype).
;           FStar.BV.bv_t n == any_result ==>
;           (forall (return_val: Prims.eqtype).
;               return_val == FStar.BV.bv_t n ==>
;               FStar.BV.bv_t n == return_val ==>
;               (forall (any_result: Prims.prop).
;                   a == b == any_result ==>
;                   (n > 0 ==> n >= 0) /\
;                   (forall (_: Prims.squash (a == b)).
;                       (* - Could not prove post-condition *) n > 0 ==> n >= 0))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       a == b /\
;       (forall (pure_result: Prims.unit). FStar.BV.bv2int a == FStar.BV.bv2int b ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv2int_fun’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(143,4-143,6)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(140,36-140,37)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(143,4-143,6)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(143,4-143,6)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.UInt128.fst(143,4-143,6)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(143,4-143,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.eqtype)
              ;; def=FStar.BV.fsti(46,20-46,26); use=FStar.UInt128.fst(143,4-143,6)
              (= (FStar.BV.bv_t @x0) @x4))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(143,4-143,6)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.eqtype)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(143,4-143,6)
                 (= @x5 (FStar.BV.bv_t @x0))
                 ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fst(143,4-143,6)
                 (= (FStar.BV.bv_t @x0) @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(143,4-143,6)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.prop)
                    ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.UInt128.fst(143,4-143,6)
                    (= (Prims.eq2 U_zero (FStar.BV.bv_t @x0) @x1 @x2) @x6))
                   ;; def=FStar.UInt128.fst(143,4-143,6); use=FStar.UInt128.fst(143,4-143,6)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(143,4-143,6)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(140,36-140,37)
                     (or
                      label_2
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(143,4-143,6)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.UInt128.fst(143,4-143,6); use=FStar.UInt128.fst(143,4-143,6)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(143,4-143,6)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(140,36-140,37)
                       (or
                        label_3
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(143,4-143,6)
                        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.UInt128.fst(141,20-141,26); use=FStar.UInt128.fst(143,4-143,6)
           (= @x1 @x2)
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(143,4-143,6)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(142,19-142,39); use=FStar.UInt128.fst(143,4-143,6)
               (or
                label_5
                ;; def=FStar.UInt128.fst(142,19-142,39); use=FStar.UInt128.fst(143,4-143,6)
                (= (FStar.BV.bv2int @x0 @x1) (FStar.BV.bv2int @x0 @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(143,4-143,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(143,4-143,6)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(143,4-143,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(143,4-143,6)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x3 @x4)))
            :qid @query.8)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.bv2int_fun, 1)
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
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bv2int_fun’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(143,4-143,6)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(140,36-140,37)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(143,4-143,6)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(143,4-143,6)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(140,36-140,37)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(143,4-143,6)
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

; QUERY ID: (FStar.UInt128.bv2int_fun, 2)
; STATUS: unsat
