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

(declare-fun FStar.Pervasives.ambient (Universe Term Term) Term)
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
; Constructor
(declare-fun FStar.UInt128.Mkuint128 (Term Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@high (Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@low (Term) Term)
(declare-fun FStar.UInt128.n (Dummy_sort) Term)
(declare-fun FStar.UInt128.t (Dummy_sort) Term)
; Constructor
(declare-fun FStar.UInt128.uint128 () Term)
(declare-fun FStar.UInt128.uu___0 () Term)
(declare-fun FStar.UInt128.uu___1 () Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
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
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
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
; Discriminator definition
(define-fun is-FStar.UInt128.Mkuint128 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 239)
  (=
   __@x0
   (FStar.UInt128.Mkuint128
    (FStar.UInt128.Mkuint128_@low __@x0)
    (FStar.UInt128.Mkuint128_@high __@x0)))))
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
; Assumption: FStar.UInt128.uint128__uu___haseq
;;; Fact-ids: Name FStar.UInt128.uint128__uu___haseq; Namespace FStar.UInt128
(assert
 (! (Valid (Prims.hasEq U_zero FStar.UInt128.uint128))
  :named assumption_FStar.UInt128.uint128__uu___haseq))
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
; inversion axiom
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt128.uint128) (is-FStar.UInt128.Mkuint128 @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt128.uint128))
    :qid fuel_guarded_inversion_FStar.UInt128.uint128))
  :named fuel_guarded_inversion_FStar.UInt128.uint128))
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
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (HasType FStar.UInt128.uint128 (Tm_type U_zero)) :named kinding_FStar.UInt128.uint128@tok))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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

; Encoding query formula : forall (n: Prims.nat) (num: FStar.UInt.uint_t n) (n': Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n' + n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.shift_bound’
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
   ;; def=FStar.UInt128.fst(379,0-380,48); use=FStar.UInt128.fst(379,0-380,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(380,31-380,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(380,31-380,37)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x2 @x0)) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.shift_bound, 1)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (num: FStar.UInt.uint_t n) (n': Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         num * Prims.pow2 n' <= Prims.pow2 (n' + n) - Prims.pow2 n' ==> p pure_result) ==>
;     (Prims.pow2 n' > 0 ==> Prims.pow2 n' >= 0) /\
;     (forall (return_val: Prims.nat).
;         return_val == Prims.pow2 n' ==>
;         num <= Prims.pow2 n - 1 /\
;         (forall (pure_result: Prims.unit).
;             num * Prims.pow2 n' <= (Prims.pow2 n - 1) * Prims.pow2 n' ==>
;             (forall (pure_result: Prims.unit).
;                 (Prims.pow2 n - 1) * Prims.pow2 n' =
;                 Prims.pow2 n * Prims.pow2 n' - 1 * Prims.pow2 n' ==>
;                 (forall (pure_result: Prims.unit).
;                     Prims.pow2 n' * Prims.pow2 n = Prims.pow2 (n' + n) ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_bound’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(382,2-384,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(380,8-380,48); use=FStar.UInt128.fst(382,2-384,21)
              (or
               label_2
               ;; def=FStar.UInt128.fst(380,8-380,48); use=FStar.UInt128.fst(382,2-384,21)
               (<=
                (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.pow2 @x2)))
                (BoxInt_proj_0
                 (Prims.op_Subtraction (Prims.pow2 (Prims.op_Addition @x2 @x0)) (Prims.pow2 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(382,2-384,21)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(382,2-384,21)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(382,2-384,21)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(382,2-384,21)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(382,2-384,21)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(382,27-382,36)
           (> (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(382,27-382,36)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(382,27-382,36)
            (>= (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(382,2-384,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(382,2-384,21)
              (= @x4 (Prims.pow2 @x2)))
             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(382,7-382,26)
             (and
              ;; def=FStar.Math.Lemmas.fsti(32,12-32,20); use=FStar.UInt128.fst(382,7-382,26)
              (or
               label_4
               ;; def=FStar.Math.Lemmas.fsti(32,12-32,20); use=FStar.UInt128.fst(382,7-382,26)
               (<=
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0 (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(382,7-382,26)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  ;; def=FStar.Math.Lemmas.fsti(33,12-33,28); use=FStar.UInt128.fst(382,7-382,26)
                  (<=
                   (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.pow2 @x2)))
                   (BoxInt_proj_0
                    (Prims.op_Star
                     (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1))
                     (Prims.pow2 @x2)))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(383,7-383,30)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.Math.Lemmas.fsti(99,8-99,37); use=FStar.UInt128.fst(383,7-383,30)
                     (=
                      (Prims.op_Star
                       (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1))
                       (Prims.pow2 @x2))
                      (Prims.op_Subtraction
                       (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x2))
                       (Prims.op_Star (BoxInt 1) (Prims.pow2 @x2)))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(384,7-384,16)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(384,7-384,16)
                        (=
                         (Prims.op_Star (Prims.pow2 @x2) (Prims.pow2 @x0))
                         (Prims.pow2 (Prims.op_Addition @x2 @x0))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(384,7-384,16)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(384,7-384,16)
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

; QUERY ID: (FStar.UInt128.shift_bound, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat) (num1: FStar.UInt.uint_t n1) (num2: FStar.UInt.uint_t n2).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) n1 + n2 >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.append_uint’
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
   ;; def=FStar.UInt128.fst(386,0-386,105); use=FStar.UInt128.fst(386,0-386,105)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1)))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(386,98-386,105)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(386,98-386,105)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.append_uint, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat) (num1: FStar.UInt.uint_t n1) (num2: FStar.UInt.uint_t n2).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     num2 * Prims.pow2 n1 <= Prims.pow2 (n1 + n2) - Prims.pow2 n1 ==>
;     FStar.UInt.size (num1 + num2 * Prims.pow2 n1) (n1 + n2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let append_uint’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(388,2-388,13)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Prims.unit)
          ;; def=FStar.UInt128.fst(380,8-380,48); use=FStar.UInt128.fst(388,2-388,13)
          (<=
           (BoxInt_proj_0 (Prims.op_Star @x3 (Prims.pow2 @x0)))
           (BoxInt_proj_0
            (Prims.op_Subtraction (Prims.pow2 (Prims.op_Addition @x0 @x1)) (Prims.pow2 @x0)))))
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(389,2-389,23)
         (or
          label_1
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(389,2-389,23)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(389,2-389,23)
           (FStar.UInt.size
            (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
            (Prims.op_Addition @x0 @x1)))))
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

; QUERY ID: (FStar.UInt128.append_uint, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.UInt128.fst(391,20-391,35); use=FStar.UInt128.fst(391,20-391,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(391,28-391,34); use=FStar.UInt128.fst(391,28-391,34)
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


; Encoding query formula : forall (n1: Prims.nat{n1 > 0})
;   (n2: Prims.nat{n2 > 0})
;   (num1: FStar.UInt.uint_t n1)
;   (num2: FStar.UInt.uint_t n2)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n1 + n2 >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.to_vec_append’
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
   ;; def=FStar.UInt128.fst(391,0-392,97); use=FStar.UInt128.fst(391,0-392,97)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
       (HasType @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(392,22-392,33)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(392,22-392,33)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.to_vec_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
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
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt128.append_uint (Term Term Term Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; Equation for FStar.UInt128.append_uint
;;; Fact-ids: Name FStar.UInt128.append_uint; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(387,4-387,15); use=FStar.UInt128.fst(387,4-387,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.UInt128.append_uint @x0 @x1 @x2 @x3)
     (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0))))
    :pattern ((FStar.UInt128.append_uint @x0 @x1 @x2 @x3))
    :qid equation_FStar.UInt128.append_uint))
  :named equation_FStar.UInt128.append_uint))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
;;; Fact-ids: Name FStar.UInt128.append_uint; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(387,4-387,15); use=FStar.UInt128.fst(387,4-387,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 (FStar.UInt.uint_t @x0))
      (HasType @x3 (FStar.UInt.uint_t @x1)))
     (HasType
      (FStar.UInt128.append_uint @x0 @x1 @x2 @x3)
      (FStar.UInt.uint_t (Prims.op_Addition @x0 @x1))))
    :pattern ((FStar.UInt128.append_uint @x0 @x1 @x2 @x3))
    :qid typing_FStar.UInt128.append_uint))
  :named typing_FStar.UInt128.append_uint))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
 (! ;; def=FStar.UInt128.fst(391,20-391,35); use=FStar.UInt128.fst(393,4-393,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(391,28-391,34); use=FStar.UInt128.fst(393,4-393,17)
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



; Encoding query formula : forall (n1: Prims.nat{n1 > 0})
;   (n2: Prims.nat{n2 > 0})
;   (num1: FStar.UInt.uint_t n1)
;   (num2: FStar.UInt.uint_t n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.to_vec (FStar.UInt128.append_uint num1 num2) ==
;         FStar.Seq.Base.append (FStar.UInt.to_vec num2) (FStar.UInt.to_vec num1) ==>
;         p pure_result) ==>
;     (n2 >= 0 /\ n2 > 0 ==> n2 > 0) /\
;     (forall (any_result: n2: Prims.nat{n2 > 0}).
;         n2 == any_result ==>
;         (n1 >= 0 /\ n1 > 0 ==> n1 > 0) /\
;         (forall (any_result: n1: Prims.nat{n1 > 0}).
;             n1 == any_result ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.UInt.from_vec (FStar.Seq.Base.append (FStar.UInt.to_vec num2)
;                       (FStar.UInt.to_vec num1)) =
;                 FStar.UInt.from_vec (FStar.UInt.to_vec num2) * Prims.pow2 n1 +
;                 FStar.UInt.from_vec (FStar.UInt.to_vec num1) ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let to_vec_append’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
       (HasType @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(394,2-394,57)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt128.fst(392,8-392,97); use=FStar.UInt128.fst(394,2-394,57)
              (or
               label_2
               ;; def=FStar.UInt128.fst(392,8-392,97); use=FStar.UInt128.fst(394,2-394,57)
               (=
                (FStar.UInt.to_vec
                 (Prims.op_Addition @x0 @x1)
                 (FStar.UInt128.append_uint @x0 @x1 @x2 @x3))
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.UInt.to_vec @x1 @x3)
                 (FStar.UInt.to_vec @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,2-394,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,2-394,57)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,2-394,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,2-394,57)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(394,2-394,57)
         (and
          (implies
           ;; def=FStar.UInt128.fst(391,47-391,53); use=FStar.UInt128.fst(394,2-394,57)
           (and
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(394,2-394,57)
            (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt128.fst(391,47-391,53); use=FStar.UInt128.fst(394,2-394,57)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(393,23-393,25)
           (or
            label_3
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(394,2-394,57)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(394,2-394,57)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
              ;; def=FStar.UInt.fsti(225,19-225,20); use=FStar.UInt128.fst(394,2-394,57)
              (= @x1 @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(394,2-394,57)
             (and
              (implies
               ;; def=FStar.UInt128.fst(391,28-391,34); use=FStar.UInt128.fst(394,2-394,57)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(394,2-394,57)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=FStar.UInt128.fst(391,28-391,34); use=FStar.UInt128.fst(394,2-394,57)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(393,19-393,21)
               (or
                label_4
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(394,2-394,57)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(394,2-394,57)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                  ;; def=FStar.UInt.fsti(225,29-225,30); use=FStar.UInt128.fst(394,2-394,57)
                  (= @x0 @x6))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(394,7-394,19)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.unit)
                     ;; def=FStar.UInt.fsti(226,8-226,85); use=FStar.UInt128.fst(394,7-394,19)
                     (=
                      (FStar.UInt.from_vec
                       (Prims.op_Addition @x1 @x0)
                       (FStar.Seq.Base.append
                        U_zero
                        Prims.bool
                        (FStar.UInt.to_vec @x1 @x3)
                        (FStar.UInt.to_vec @x0 @x2)))
                      (Prims.op_Addition
                       (Prims.op_Star
                        (FStar.UInt.from_vec @x1 (FStar.UInt.to_vec @x1 @x3))
                        (Prims.pow2 @x0))
                       (FStar.UInt.from_vec @x0 (FStar.UInt.to_vec @x0 @x2)))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,7-394,19)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(394,7-394,19)
                     (ApplyTT @x4 @x7)))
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

; QUERY ID: (FStar.UInt128.to_vec_append, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.__proj__Mkuint128__item__high (Term) Term)
(declare-fun FStar.UInt128.__proj__Mkuint128__item__low (Term) Term)
(declare-fun FStar.UInt128.v (Term) Term)
(declare-fun FStar.UInt128.vec128 (Term) Term)
(declare-fun FStar.UInt128.vec64 (Term) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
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
; Equation for FStar.UInt128.vec128
;;; Fact-ids: Name FStar.UInt128.vec128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(396,4-396,10); use=FStar.UInt128.fst(396,4-396,10)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.vec128 @x0) (FStar.UInt.to_vec (BoxInt 128) (FStar.UInt128.v @x0)))
    :pattern ((FStar.UInt128.vec128 @x0))
    :qid equation_FStar.UInt128.vec128))
  :named equation_FStar.UInt128.vec128))
; Equation for FStar.UInt128.vec64
;;; Fact-ids: Name FStar.UInt128.vec64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(397,4-397,9); use=FStar.UInt128.fst(397,4-397,9)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.vec64 @x0) (FStar.UInt.to_vec (BoxInt 64) (FStar.UInt64.v @x0)))
    :pattern ((FStar.UInt128.vec64 @x0))
    :qid equation_FStar.UInt128.vec64))
  :named equation_FStar.UInt128.vec64))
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
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
; free var typing
;;; Fact-ids: Name FStar.UInt128.vec128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(396,4-396,10); use=FStar.UInt128.fst(396,4-396,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt128.t Dummy_value))
     (HasType (FStar.UInt128.vec128 @x0) (FStar.BitVector.bv_t (BoxInt 128))))
    :pattern ((FStar.UInt128.vec128 @x0))
    :qid typing_FStar.UInt128.vec128))
  :named typing_FStar.UInt128.vec128))
; free var typing
;;; Fact-ids: Name FStar.UInt128.vec64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(397,4-397,9); use=FStar.UInt128.fst(397,4-397,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt128.vec64 @x0) (FStar.BitVector.bv_t (BoxInt 64))))
    :pattern ((FStar.UInt128.vec64 @x0))
    :qid typing_FStar.UInt128.vec64))
  :named typing_FStar.UInt128.vec64))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt128.vec128 a ==
;         FStar.Seq.Base.append (FStar.UInt128.vec64 a.high) (FStar.UInt128.vec64 a.low) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.to_vec (FStar.UInt128.append_uint (FStar.UInt64.v a.low) (FStar.UInt64.v a.high)) ==
;         FStar.Seq.Base.append (FStar.UInt.to_vec (FStar.UInt64.v a.high))
;           (FStar.UInt.to_vec (FStar.UInt64.v a.low)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let to_vec_v’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(401,2-401,44)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(401,2-401,44)
              (or
               label_2
               ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(401,2-401,44)
               (=
                (FStar.UInt128.vec128 @x0)
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                 (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x0))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(401,2-401,44)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.UInt128.fst(392,8-392,97); use=FStar.UInt128.fst(401,2-401,15)
             (=
              (FStar.UInt.to_vec
               (BoxInt 128)
               (FStar.UInt128.append_uint
                (BoxInt 64)
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))))
              (FStar.Seq.Base.append
               U_zero
               Prims.bool
               (FStar.UInt.to_vec
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0)))
               (FStar.UInt.to_vec
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(401,2-401,44)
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

; QUERY ID: (FStar.UInt128.to_vec_v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n1: Prims.pos) (n2: Prims.pos).
;     (n1 > 0 ==> n1 >= 0) /\
;     (forall (a1: FStar.BitVector.bv_t n1).
;         (n1 > 0 ==> n1 >= 0) /\
;         (forall (b1: FStar.BitVector.bv_t n1).
;             (n2 > 0 ==> n2 >= 0) /\
;             (forall (a2: FStar.BitVector.bv_t n2).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n2 > 0 ==> n2 >= 0)))) /\
; (forall (n1: Prims.pos)
;     (n2: Prims.pos)
;     (a1: FStar.BitVector.bv_t n1)
;     (b1: FStar.BitVector.bv_t n1)
;     (a2: FStar.BitVector.bv_t n2)
;     (b2: FStar.BitVector.bv_t n2)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logand_vec_append’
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
   ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
   (and
    ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
       ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(403,53-403,55)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,53-403,55)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,53-403,55)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
        (forall ((@x2 Term))
         (! (implies
           (HasType @x2 (FStar.BitVector.bv_t @x0))
           ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(403,53-403,55)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,53-403,55)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,53-403,55)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.BitVector.bv_t @x0))
               ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(403,73-403,75)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,73-403,75)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,73-403,75)
                  (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (FStar.BitVector.bv_t @x1))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(403,73-403,75)
                    (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,73-403,75)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(403,73-403,75)
                    (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt128.fst(403,0-405,72); use=FStar.UInt128.fst(403,0-405,72)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        (HasType @x2 (FStar.BitVector.bv_t @x0))
        (HasType @x3 (FStar.BitVector.bv_t @x0))
        (HasType @x4 (FStar.BitVector.bv_t @x1))
        (HasType @x5 (FStar.BitVector.bv_t @x1))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(404,8-405,72)
       (and
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(405,24-405,33)
        (or
         label_5
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(405,24-405,33)
         (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(404,8-405,72)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.pos)
            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(404,8-405,72)
            (= @x7 (Prims.op_Addition @x0 @x1)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(404,8-405,72)
           (and
            ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(405,34-405,52)
            (or
             label_6
             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(405,34-405,52)
             (=
              (FStar.Seq.Base.length
               U_zero
               Prims.bool
               (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
              (Prims.op_Addition @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(404,8-405,72)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(404,8-405,72)
                (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(405,53-405,71)
               (or
                label_7
                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(405,53-405,71)
                (=
                 (FStar.Seq.Base.length
                  U_zero
                  Prims.bool
                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                 (Prims.op_Addition @x0 @x1))))
              :qid @query.6))))
          :qid @query.5))))
      :qid @query.4))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logand_vec_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logand_vec.fuel_instrumented (Fuel Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_76c5ba19e4bb29f744e6a263eea01382 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(407,6-407,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_76c5ba19e4bb29f744e6a263eea01382))
  :named refinement_kinding_Tm_refine_76c5ba19e4bb29f744e6a263eea01382))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(407,6-407,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(178,33-178,46); use=FStar.UInt128.fst(407,6-407,20)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.logand_vec @x2 @x3 @x4)
          (FStar.BitVector.logand_vec @x5 @x6 @x7)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_76c5ba19e4bb29f744e6a263eea01382))
  :named refinement_interpretation_Tm_refine_76c5ba19e4bb29f744e6a263eea01382))
; haseq for Tm_refine_76c5ba19e4bb29f744e6a263eea01382
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(407,6-407,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_76c5ba19e4bb29f744e6a263eea01382))
  :named haseqTm_refine_76c5ba19e4bb29f744e6a263eea01382))
; Encoding query formula : forall (n1: Prims.pos)
;   (n2: Prims.pos)
;   (a1: FStar.BitVector.bv_t n1)
;   (b1: FStar.BitVector.bv_t n1)
;   (a2: FStar.BitVector.bv_t n2)
;   (b2: FStar.BitVector.bv_t n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.append (FStar.BitVector.logand_vec a1 b1) (FStar.BitVector.logand_vec a2 b2) ==
;         FStar.BitVector.logand_vec (FStar.Seq.Base.append a1 a2) (FStar.Seq.Base.append b1 b2) ==>
;         p pure_result) ==>
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2 /\
;             (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                 return_val == FStar.Seq.Base.append b1 b2 ==>
;                 (forall (any_result: FStar.BitVector.bv_t (n1 + n2)).
;                     FStar.BitVector.logand_vec (FStar.Seq.Base.append a1 a2)
;                       (FStar.Seq.Base.append b1 b2) ==
;                     any_result ==>
;                     (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                         return_val ==
;                         FStar.BitVector.logand_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==>
;                         FStar.BitVector.logand_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==
;                         return_val ==>
;                         FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logand_vec a1
;                                   b1)
;                               (FStar.BitVector.logand_vec a2 b2)) =
;                         FStar.Seq.Base.length (FStar.BitVector.logand_vec (FStar.Seq.Base.append a1
;                                   a2)
;                               (FStar.Seq.Base.append b1 b2)) /\
;                         (forall (i:
;                             Prims.nat
;                               { i <
;                                 FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logand_vec
;                                           a1
;                                           b1)
;                                       (FStar.BitVector.logand_vec a2 b2)) }).
;                             {:pattern
; 
;                               FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logand_vec
;                                         a1
;                                         b1)
;                                     (FStar.BitVector.logand_vec a2 b2))
;                                 i;
;                               FStar.Seq.Base.index (FStar.BitVector.logand_vec (FStar.Seq.Base.append
;                                         a1
;                                         a2)
;                                     (FStar.Seq.Base.append b1 b2))
;                                 i}
;                             FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logand_vec a1
;                                       b1)
;                                   (FStar.BitVector.logand_vec a2 b2))
;                               i ==
;                             FStar.Seq.Base.index (FStar.BitVector.logand_vec (FStar.Seq.Base.append a1
;                                       a2)
;                                   (FStar.Seq.Base.append b1 b2))
;                               i) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.BitVector.logand_vec a1
;                                       b1)
;                                   (FStar.BitVector.logand_vec a2 b2))
;                               (FStar.BitVector.logand_vec (FStar.Seq.Base.append a1 a2)
;                                   (FStar.Seq.Base.append b1 b2)) ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_vec_append’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.BitVector.bv_t @x0))
       (HasType @x3 (FStar.BitVector.bv_t @x0))
       (HasType @x4 (FStar.BitVector.bv_t @x1))
       (HasType @x5 (FStar.BitVector.bv_t @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(407,2-408,85)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.UInt128.fst(404,8-405,72); use=FStar.UInt128.fst(407,2-408,85)
              (or
               label_2
               ;; def=FStar.UInt128.fst(404,8-405,72); use=FStar.UInt128.fst(407,2-408,85)
               (=
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.BitVector.logand_vec @x0 @x2 @x3)
                 (FStar.BitVector.logand_vec @x1 @x4 @x5))
                (FStar.BitVector.logand_vec
                 (Prims.op_Addition @x0 @x1)
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,2-408,85)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,2-408,85)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,2-408,85)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,2-408,85)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(407,2-408,85)
         (and
          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(408,37-408,46)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(408,37-408,46)
           (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(407,2-408,85)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.pos)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(407,2-408,85)
              (= @x7 (Prims.op_Addition @x0 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(407,2-408,85)
             (and
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(408,47-408,65)
              (or
               label_4
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(408,47-408,65)
               (=
                (FStar.Seq.Base.length
                 U_zero
                 Prims.bool
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
                (Prims.op_Addition @x0 @x1)))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(407,2-408,85)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(407,2-408,85)
                  (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(407,2-408,85)
                 (and
                  ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(408,66-408,84)
                  (or
                   label_5
                   ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(408,66-408,84)
                   (=
                    (FStar.Seq.Base.length
                     U_zero
                     Prims.bool
                     (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                    (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(407,2-408,85)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(407,2-408,85)
                      (= @x9 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(407,2-408,85)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                         ;; def=FStar.BitVector.fsti(45,49-45,57); use=FStar.UInt128.fst(408,21-408,85)
                         (=
                          (FStar.BitVector.logand_vec
                           (Prims.op_Addition @x0 @x1)
                           (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                           (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                          @x10))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(407,2-408,85)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(407,2-408,85)
                            (=
                             @x11
                             (FStar.BitVector.logand_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                            ;; def=FStar.Seq.Base.fsti(176,43-176,45); use=FStar.UInt128.fst(407,2-408,85)
                            (=
                             (FStar.BitVector.logand_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                             @x11))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(407,6-407,20)
                           (and
                            ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(407,6-407,20)
                            (or
                             label_6
                             ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(407,6-407,20)
                             (=
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logand_vec @x0 @x2 @x3)
                                (FStar.BitVector.logand_vec @x1 @x4 @x5)))
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.BitVector.logand_vec
                                (Prims.op_Addition @x0 @x1)
                                (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                            ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.UInt128.fst(407,6-407,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType
                                @x12
                                (Tm_refine_76c5ba19e4bb29f744e6a263eea01382 @x0 @x2 @x3 @x1 @x4 @x5))
                               ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(407,6-407,20)
                               (or
                                label_7
                                ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(407,6-407,20)
                                (=
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logand_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logand_vec @x1 @x4 @x5))
                                  @x12)
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logand_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                  @x12))))
                              :pattern
                               ((FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.Seq.Base.append
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x2 @x3)
                                  (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x1 @x4 @x5))
                                 @x12)
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.BitVector.logand_vec.fuel_instrumented
                                  ZFuel
                                  (Prims.op_Addition @x0 @x1)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                 @x12))
                              :qid @query.8))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(407,6-407,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(407,6-407,20)
                                (Valid
                                 ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(407,6-407,20)
                                 (FStar.Seq.Base.equal
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logand_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logand_vec @x1 @x4 @x5))
                                  (FStar.BitVector.logand_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,6-407,20)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(407,6-407,20)
                                (ApplyTT @x6 @x12)))
                              :qid @query.9))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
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

; QUERY ID: (FStar.UInt128.logand_vec_append, 2)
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
; Encoding query formula : forall (n1: Prims.pos) (n2: Prims.pos).
;   (n1 > 0 ==> n1 >= 0) /\
;   (forall (a1: FStar.BitVector.bv_t n1).
;       (n1 > 0 ==> n1 >= 0) /\
;       (forall (b1: FStar.BitVector.bv_t n1).
;           (n2 > 0 ==> n2 >= 0) /\
;           (forall (a2: FStar.BitVector.bv_t n2).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n2 > 0 ==> n2 >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_vec_append’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(407,2-408,85)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(406,23-406,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(407,2-408,85)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.BitVector.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(407,2-408,85)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(406,23-406,25)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(407,2-408,85)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.BitVector.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(407,2-408,85)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(406,27-406,29)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(407,2-408,85)
                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.BitVector.bv_t @x1))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(407,2-408,85)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(406,27-406,29)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(407,2-408,85)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.logand_vec_append, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t) (r: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==> FStar.UInt128.n > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logand’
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
   ;; def=FStar.UInt128.fsti(66,0-68,48); use=FStar.UInt128.fsti(66,0-68,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt128.t Dummy_value))
       (HasType @x1 (FStar.UInt128.t Dummy_value))
       (HasType @x2 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(66,14-66,32)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(68,21-68,22)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(66,14-66,32)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(66,14-66,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(66,14-66,32)
           (= (FStar.UInt128.n Dummy_value) @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(66,14-66,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fsti(66,14-66,32)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(68,36-68,37)
             (or
              label_2
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(66,14-66,32)
              (> (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.logand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.logand (Term Term Term) Term)
(declare-fun FStar.UInt64.logand (Term Term) Term)
(declare-fun Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb (Term Term) Term)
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
; haseq for Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1))))
    :qid haseqTm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named haseqTm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt64.fsti(187,21-187,43)
      (=
       (FStar.UInt.logand (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named refinement_interpretation_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named refinement_kinding_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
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
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,4-185,10); use=FStar.UInt64.fsti(185,4-185,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.logand @x0 @x1) (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1)))
    :pattern ((FStar.UInt64.logand @x0 @x1))
    :qid typing_FStar.UInt64.logand))
  :named typing_FStar.UInt64.logand))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t).
;   (forall (r: FStar.UInt128.t).
;       (* - Could not prove post-condition *)
;       FStar.UInt128.n >= 0 /\
;       (forall (any_result: Prims.int).
;           FStar.UInt128.n == any_result ==>
;           (forall (any_result: Type0).
;               FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;               Prims.hasEq (FStar.UInt.uint_t FStar.UInt128.n)))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logand (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.logand (FStar.UInt64.v a.low) (FStar.UInt64.v b.low) =
;           FStar.UInt64.v pure_result ==>
;           FStar.UInt64.logand a.low b.low == pure_result ==>
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt.logand (FStar.UInt64.v a.high) (FStar.UInt64.v b.high) =
;               FStar.UInt64.v pure_result ==>
;               FStar.UInt64.logand a.high b.high == pure_result ==>
;               (forall (any_result: FStar.UInt128.uint128).
;                   FStar.UInt128.Mkuint128 (FStar.UInt64.logand a.low b.low)
;                     (FStar.UInt64.logand a.high b.high) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) ==>
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.UInt128.vec128 any_result ==
;                           FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                             (FStar.UInt128.vec64 any_result.low) ==>
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.append (FStar.BitVector.logand_vec (FStar.UInt128.vec64
;                                         a.high)
;                                     (FStar.UInt128.vec64 b.high))
;                                 (FStar.BitVector.logand_vec (FStar.UInt128.vec64 a.low)
;                                     (FStar.UInt128.vec64 b.low)) ==
;                               FStar.BitVector.logand_vec (FStar.Seq.Base.append (FStar.UInt128.vec64
;                                         a.high)
;                                     (FStar.UInt128.vec64 a.low))
;                                 (FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                     (FStar.UInt128.vec64 b.low)) ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt128.vec128 a ==
;                                   FStar.Seq.Base.append (FStar.UInt128.vec64 a.high)
;                                     (FStar.UInt128.vec64 a.low) ==>
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.UInt128.vec128 b ==
;                                       FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                         (FStar.UInt128.vec64 b.low) ==>
;                                       FStar.UInt128.vec128 any_result ==
;                                       FStar.BitVector.logand_vec (FStar.UInt128.vec128 a)
;                                         (FStar.UInt128.vec128 b) /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.UInt128.vec128 any_result ==
;                                           FStar.BitVector.logand_vec (FStar.UInt128.vec128 a)
;                                             (FStar.UInt128.vec128 b) ==>
;                                           (forall (any_result: FStar.UInt128.t).
;                                               any_result ==
;                                               FStar.UInt128.Mkuint128
;                                                 (FStar.UInt64.logand a.low b.low)
;                                                 (FStar.UInt64.logand a.high b.high) ==>
;                                               (forall (return_val: FStar.UInt128.t).
;                                                   return_val == any_result ==> p return_val)))))))))
;           ))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt.logand (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logand (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           pure_result ==
;           FStar.UInt128.Mkuint128 (FStar.UInt64.logand a.low b.low)
;             (FStar.UInt64.logand a.high b.high) ==>
;           (forall (return_val: FStar.UInt128.t). return_val == pure_result ==> p return_val)))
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
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(412,59-422,3); use=FStar.UInt128.fst(412,59-422,3)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.UInt128.t Dummy_value))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(412,59-422,3)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(412,21-412,22)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(412,59-422,3)
            (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(412,59-422,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.int)
               ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fst(412,59-422,3)
               (= (FStar.UInt128.n Dummy_value) @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(412,59-422,3)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Tm_type U_zero))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.UInt128.fst(412,59-422,3)
                  (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(412,21-412,22)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(412,59-422,3)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(412,59-422,3)
                   (Prims.hasEq U_zero (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(412,59-422,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fst(412,21-412,55); use=FStar.UInt128.fst(412,59-422,3)
               (or
                label_4
                ;; def=FStar.UInt128.fst(412,21-412,55); use=FStar.UInt128.fst(412,59-422,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logand (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(413,22-413,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt128.fst(413,22-413,28)
              (=
               (FStar.UInt.logand
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x1)))
               (FStar.UInt64.v @x3))
              ;; def=FStar.UInt128.fst(114,24-413,40); use=FStar.UInt128.fst(412,59-422,3)
              (=
               (FStar.UInt64.logand
                (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                (FStar.UInt128.__proj__Mkuint128__item__low @x1))
               @x3))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(414,23-414,29)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt128.fst(414,23-414,29)
                 (=
                  (FStar.UInt.logand
                   (BoxInt 64)
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                  (FStar.UInt64.v @x4))
                 ;; def=FStar.UInt128.fst(114,36-414,43); use=FStar.UInt128.fst(412,59-422,3)
                 (=
                  (FStar.UInt64.logand
                   (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                   (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(412,59-422,3)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt128.uint128)
                    ;; def=FStar.UInt128.fst(413,6-414,43); use=FStar.UInt128.fst(413,6-414,43)
                    (=
                     (FStar.UInt128.Mkuint128
                      (FStar.UInt64.logand
                       (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                      (FStar.UInt64.logand
                       (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                     @x5))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(415,2-415,10)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.unit)
                       ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(415,2-415,10)
                       (=
                        (FStar.UInt128.vec128 @x5)
                        (FStar.Seq.Base.append
                         U_zero
                         Prims.bool
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(416,2-416,8)
                      (and
                       ;; def=FStar.UInt128.fst(416,9-416,62); use=FStar.UInt128.fst(416,2-416,8)
                       (or
                        label_5
                        ;; def=FStar.UInt128.fst(416,9-416,62); use=FStar.UInt128.fst(416,2-416,8)
                        (=
                         (FStar.UInt128.vec128 @x5)
                         (FStar.Seq.Base.append
                          U_zero
                          Prims.bool
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(416,2-416,8)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.unit)
                           ;; def=FStar.UInt128.fst(416,9-416,62); use=FStar.UInt128.fst(416,2-416,8)
                           (=
                            (FStar.UInt128.vec128 @x5)
                            (FStar.Seq.Base.append
                             U_zero
                             Prims.bool
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(417,2-417,19)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=FStar.UInt128.fst(404,8-405,72); use=FStar.UInt128.fst(417,2-417,19)
                              (=
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logand_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                                (FStar.BitVector.logand_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))
                               (FStar.BitVector.logand_vec
                                (BoxInt 128)
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0)))
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(419,2-419,10)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.unit)
                                 ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(419,2-419,10)
                                 (=
                                  (FStar.UInt128.vec128 @x0)
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__low @x0)))))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(420,2-420,10)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 Prims.unit)
                                    ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(420,2-420,10)
                                    (=
                                     (FStar.UInt128.vec128 @x1)
                                     (FStar.Seq.Base.append
                                      U_zero
                                      Prims.bool
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__low @x1)))))
                                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(421,2-421,8)
                                   (and
                                    ;; def=FStar.UInt128.fst(421,9-421,58); use=FStar.UInt128.fst(421,2-421,8)
                                    (or
                                     label_6
                                     ;; def=FStar.UInt128.fst(421,9-421,58); use=FStar.UInt128.fst(421,2-421,8)
                                     (=
                                      (FStar.UInt128.vec128 @x5)
                                      (FStar.BitVector.logand_vec
                                       (BoxInt 128)
                                       (FStar.UInt128.vec128 @x0)
                                       (FStar.UInt128.vec128 @x1))))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(421,2-421,8)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.unit)
                                        ;; def=FStar.UInt128.fst(421,9-421,58); use=FStar.UInt128.fst(421,2-421,8)
                                        (=
                                         (FStar.UInt128.vec128 @x5)
                                         (FStar.BitVector.logand_vec
                                          (BoxInt 128)
                                          (FStar.UInt128.vec128 @x0)
                                          (FStar.UInt128.vec128 @x1))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(412,59-422,3)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 (FStar.UInt128.t Dummy_value))
                                           ;; def=FStar.UInt128.fst(410,27-422,3); use=FStar.UInt128.fst(412,59-422,3)
                                           (=
                                            @x12
                                            (FStar.UInt128.Mkuint128
                                             (FStar.UInt64.logand
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                                             (FStar.UInt64.logand
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
                                          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (FStar.UInt128.t Dummy_value))
                                              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                              (= @x13 @x12))
                                             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                             (Valid
                                              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                              (ApplyTT @x2 @x13)))
                                            :qid @query.16)))
                                         :qid @query.15)))
                                      :qid @query.14))))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))
         :qid @query.4))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(412,59-422,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_7 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fsti(68,21-68,46); use=FStar.UInt128.fst(412,59-422,3)
               (or
                label_8
                ;; def=FStar.UInt128.fsti(68,21-68,46); use=FStar.UInt128.fst(412,59-422,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logand
                  (FStar.UInt128.n Dummy_value)
                  (FStar.UInt128.v @x0)
                  (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(412,59-422,3)
                (ApplyTT @x2 @x3)))
             :qid @query.18)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(412,59-422,3)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fst(412,21-412,55); use=FStar.UInt128.fst(412,59-422,3)
              (=
               (FStar.UInt128.v @x3)
               (FStar.UInt.logand (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))
              ;; def=FStar.UInt128.fst(412,59-422,3); use=FStar.UInt128.fst(412,59-422,3)
              (=
               @x3
               (FStar.UInt128.Mkuint128
                (FStar.UInt64.logand
                 (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                (FStar.UInt64.logand
                 (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt128.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x4 @x3))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x2 @x4)))
               :qid @query.20)))
            :qid @query.19)))
         :qid @query.17))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n1: Prims.pos) (n2: Prims.pos).
;     (n1 > 0 ==> n1 >= 0) /\
;     (forall (a1: FStar.BitVector.bv_t n1).
;         (n1 > 0 ==> n1 >= 0) /\
;         (forall (b1: FStar.BitVector.bv_t n1).
;             (n2 > 0 ==> n2 >= 0) /\
;             (forall (a2: FStar.BitVector.bv_t n2).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n2 > 0 ==> n2 >= 0)))) /\
; (forall (n1: Prims.pos)
;     (n2: Prims.pos)
;     (a1: FStar.BitVector.bv_t n1)
;     (b1: FStar.BitVector.bv_t n1)
;     (a2: FStar.BitVector.bv_t n2)
;     (b2: FStar.BitVector.bv_t n2)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logxor_vec_append’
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
   ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
   (and
    ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
       ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(424,53-424,55)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,53-424,55)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,53-424,55)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
        (forall ((@x2 Term))
         (! (implies
           (HasType @x2 (FStar.BitVector.bv_t @x0))
           ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(424,53-424,55)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,53-424,55)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,53-424,55)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.BitVector.bv_t @x0))
               ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(424,73-424,75)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,73-424,75)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,73-424,75)
                  (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (FStar.BitVector.bv_t @x1))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(424,73-424,75)
                    (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,73-424,75)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(424,73-424,75)
                    (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt128.fst(424,0-426,72); use=FStar.UInt128.fst(424,0-426,72)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        (HasType @x2 (FStar.BitVector.bv_t @x0))
        (HasType @x3 (FStar.BitVector.bv_t @x0))
        (HasType @x4 (FStar.BitVector.bv_t @x1))
        (HasType @x5 (FStar.BitVector.bv_t @x1))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(425,8-426,72)
       (and
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(426,24-426,33)
        (or
         label_5
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(426,24-426,33)
         (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(425,8-426,72)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.pos)
            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(425,8-426,72)
            (= @x7 (Prims.op_Addition @x0 @x1)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(425,8-426,72)
           (and
            ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(426,34-426,52)
            (or
             label_6
             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(426,34-426,52)
             (=
              (FStar.Seq.Base.length
               U_zero
               Prims.bool
               (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
              (Prims.op_Addition @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(425,8-426,72)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(425,8-426,72)
                (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(426,53-426,71)
               (or
                label_7
                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(426,53-426,71)
                (=
                 (FStar.Seq.Base.length
                  U_zero
                  Prims.bool
                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                 (Prims.op_Addition @x0 @x1))))
              :qid @query.6))))
          :qid @query.5))))
      :qid @query.4))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logxor_vec_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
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
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(428,6-428,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_77dc3e60a9bcf7874a04180290c33ab6))
  :named refinement_kinding_Tm_refine_77dc3e60a9bcf7874a04180290c33ab6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(428,6-428,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(178,33-178,46); use=FStar.UInt128.fst(428,6-428,20)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.logxor_vec @x2 @x3 @x4)
          (FStar.BitVector.logxor_vec @x5 @x6 @x7)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_77dc3e60a9bcf7874a04180290c33ab6))
  :named refinement_interpretation_Tm_refine_77dc3e60a9bcf7874a04180290c33ab6))
; haseq for Tm_refine_77dc3e60a9bcf7874a04180290c33ab6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(428,6-428,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_77dc3e60a9bcf7874a04180290c33ab6))
  :named haseqTm_refine_77dc3e60a9bcf7874a04180290c33ab6))
; Encoding query formula : forall (n1: Prims.pos)
;   (n2: Prims.pos)
;   (a1: FStar.BitVector.bv_t n1)
;   (b1: FStar.BitVector.bv_t n1)
;   (a2: FStar.BitVector.bv_t n2)
;   (b2: FStar.BitVector.bv_t n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.append (FStar.BitVector.logxor_vec a1 b1) (FStar.BitVector.logxor_vec a2 b2) ==
;         FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1 a2) (FStar.Seq.Base.append b1 b2) ==>
;         p pure_result) ==>
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2 /\
;             (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                 return_val == FStar.Seq.Base.append b1 b2 ==>
;                 (forall (any_result: FStar.BitVector.bv_t (n1 + n2)).
;                     FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1 a2)
;                       (FStar.Seq.Base.append b1 b2) ==
;                     any_result ==>
;                     (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                         return_val ==
;                         FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==>
;                         FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==
;                         return_val ==>
;                         FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logxor_vec a1
;                                   b1)
;                               (FStar.BitVector.logxor_vec a2 b2)) =
;                         FStar.Seq.Base.length (FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1
;                                   a2)
;                               (FStar.Seq.Base.append b1 b2)) /\
;                         (forall (i:
;                             Prims.nat
;                               { i <
;                                 FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logxor_vec
;                                           a1
;                                           b1)
;                                       (FStar.BitVector.logxor_vec a2 b2)) }).
;                             {:pattern
; 
;                               FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logxor_vec
;                                         a1
;                                         b1)
;                                     (FStar.BitVector.logxor_vec a2 b2))
;                                 i;
;                               FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.Seq.Base.append
;                                         a1
;                                         a2)
;                                     (FStar.Seq.Base.append b1 b2))
;                                 i}
;                             FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logxor_vec a1
;                                       b1)
;                                   (FStar.BitVector.logxor_vec a2 b2))
;                               i ==
;                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1
;                                       a2)
;                                   (FStar.Seq.Base.append b1 b2))
;                               i) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.BitVector.logxor_vec a1
;                                       b1)
;                                   (FStar.BitVector.logxor_vec a2 b2))
;                               (FStar.BitVector.logxor_vec (FStar.Seq.Base.append a1 a2)
;                                   (FStar.Seq.Base.append b1 b2)) ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_vec_append’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.BitVector.bv_t @x0))
       (HasType @x3 (FStar.BitVector.bv_t @x0))
       (HasType @x4 (FStar.BitVector.bv_t @x1))
       (HasType @x5 (FStar.BitVector.bv_t @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(428,2-429,85)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.UInt128.fst(425,8-426,72); use=FStar.UInt128.fst(428,2-429,85)
              (or
               label_2
               ;; def=FStar.UInt128.fst(425,8-426,72); use=FStar.UInt128.fst(428,2-429,85)
               (=
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.BitVector.logxor_vec @x0 @x2 @x3)
                 (FStar.BitVector.logxor_vec @x1 @x4 @x5))
                (FStar.BitVector.logxor_vec
                 (Prims.op_Addition @x0 @x1)
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,2-429,85)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,2-429,85)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,2-429,85)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,2-429,85)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(428,2-429,85)
         (and
          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(429,37-429,46)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(429,37-429,46)
           (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(428,2-429,85)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.pos)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(428,2-429,85)
              (= @x7 (Prims.op_Addition @x0 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(428,2-429,85)
             (and
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(429,47-429,65)
              (or
               label_4
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(429,47-429,65)
               (=
                (FStar.Seq.Base.length
                 U_zero
                 Prims.bool
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
                (Prims.op_Addition @x0 @x1)))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(428,2-429,85)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(428,2-429,85)
                  (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(428,2-429,85)
                 (and
                  ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(429,66-429,84)
                  (or
                   label_5
                   ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(429,66-429,84)
                   (=
                    (FStar.Seq.Base.length
                     U_zero
                     Prims.bool
                     (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                    (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(428,2-429,85)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(428,2-429,85)
                      (= @x9 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(428,2-429,85)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                         ;; def=FStar.BitVector.fsti(56,49-56,57); use=FStar.UInt128.fst(429,21-429,85)
                         (=
                          (FStar.BitVector.logxor_vec
                           (Prims.op_Addition @x0 @x1)
                           (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                           (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                          @x10))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(428,2-429,85)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(428,2-429,85)
                            (=
                             @x11
                             (FStar.BitVector.logxor_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                            ;; def=FStar.Seq.Base.fsti(176,43-176,45); use=FStar.UInt128.fst(428,2-429,85)
                            (=
                             (FStar.BitVector.logxor_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                             @x11))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(428,6-428,20)
                           (and
                            ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(428,6-428,20)
                            (or
                             label_6
                             ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(428,6-428,20)
                             (=
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logxor_vec @x0 @x2 @x3)
                                (FStar.BitVector.logxor_vec @x1 @x4 @x5)))
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.BitVector.logxor_vec
                                (Prims.op_Addition @x0 @x1)
                                (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                            ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.UInt128.fst(428,6-428,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType
                                @x12
                                (Tm_refine_77dc3e60a9bcf7874a04180290c33ab6 @x0 @x2 @x3 @x1 @x4 @x5))
                               ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(428,6-428,20)
                               (or
                                label_7
                                ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(428,6-428,20)
                                (=
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logxor_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logxor_vec @x1 @x4 @x5))
                                  @x12)
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logxor_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                  @x12))))
                              :pattern
                               ((FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.Seq.Base.append
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x2 @x3)
                                  (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x1 @x4 @x5))
                                 @x12)
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.BitVector.logxor_vec.fuel_instrumented
                                  ZFuel
                                  (Prims.op_Addition @x0 @x1)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                 @x12))
                              :qid @query.8))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(428,6-428,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(428,6-428,20)
                                (Valid
                                 ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(428,6-428,20)
                                 (FStar.Seq.Base.equal
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logxor_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logxor_vec @x1 @x4 @x5))
                                  (FStar.BitVector.logxor_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,6-428,20)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(428,6-428,20)
                                (ApplyTT @x6 @x12)))
                              :qid @query.9))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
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

; QUERY ID: (FStar.UInt128.logxor_vec_append, 2)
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
; Encoding query formula : forall (n1: Prims.pos) (n2: Prims.pos).
;   (n1 > 0 ==> n1 >= 0) /\
;   (forall (a1: FStar.BitVector.bv_t n1).
;       (n1 > 0 ==> n1 >= 0) /\
;       (forall (b1: FStar.BitVector.bv_t n1).
;           (n2 > 0 ==> n2 >= 0) /\
;           (forall (a2: FStar.BitVector.bv_t n2).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n2 > 0 ==> n2 >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_vec_append’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(428,2-429,85)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(427,23-427,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(428,2-429,85)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.BitVector.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(428,2-429,85)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(427,23-427,25)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(428,2-429,85)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.BitVector.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(428,2-429,85)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(427,27-427,29)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(428,2-429,85)
                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.BitVector.bv_t @x1))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(428,2-429,85)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(427,27-427,29)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(428,2-429,85)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.logxor_vec_append, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t) (r: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==> FStar.UInt128.n > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logxor’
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
   ;; def=FStar.UInt128.fsti(70,0-72,48); use=FStar.UInt128.fsti(70,0-72,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt128.t Dummy_value))
       (HasType @x1 (FStar.UInt128.t Dummy_value))
       (HasType @x2 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(70,14-70,32)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(72,21-72,22)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(70,14-70,32)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(70,14-70,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(70,14-70,32)
           (= (FStar.UInt128.n Dummy_value) @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(70,14-70,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fsti(70,14-70,32)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(72,36-72,37)
             (or
              label_2
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(70,14-70,32)
              (> (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.logxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.logxor (Term Term Term) Term)
(declare-fun FStar.UInt64.logxor (Term Term) Term)
(declare-fun Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 (Term Term) Term)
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
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.logxor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(190,30-190,31); use=FStar.UInt64.fsti(190,30-190,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
  :named refinement_kinding_Tm_refine_b87f471e80e3c2bc077d38b7026cfcf6))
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
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t).
;   (forall (r: FStar.UInt128.t).
;       (* - Could not prove post-condition *)
;       FStar.UInt128.n >= 0 /\
;       (forall (any_result: Prims.int).
;           FStar.UInt128.n == any_result ==>
;           (forall (any_result: Type0).
;               FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;               Prims.hasEq (FStar.UInt.uint_t FStar.UInt128.n)))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logxor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.logxor (FStar.UInt64.v a.low) (FStar.UInt64.v b.low) ==
;           FStar.UInt64.v pure_result ==>
;           FStar.UInt64.logxor a.low b.low == pure_result ==>
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt.logxor (FStar.UInt64.v a.high) (FStar.UInt64.v b.high) ==
;               FStar.UInt64.v pure_result ==>
;               FStar.UInt64.logxor a.high b.high == pure_result ==>
;               (forall (any_result: FStar.UInt128.uint128).
;                   FStar.UInt128.Mkuint128 (FStar.UInt64.logxor a.low b.low)
;                     (FStar.UInt64.logxor a.high b.high) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) ==>
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.UInt128.vec128 any_result ==
;                           FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                             (FStar.UInt128.vec64 any_result.low) ==>
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.append (FStar.BitVector.logxor_vec (FStar.UInt128.vec64
;                                         a.high)
;                                     (FStar.UInt128.vec64 b.high))
;                                 (FStar.BitVector.logxor_vec (FStar.UInt128.vec64 a.low)
;                                     (FStar.UInt128.vec64 b.low)) ==
;                               FStar.BitVector.logxor_vec (FStar.Seq.Base.append (FStar.UInt128.vec64
;                                         a.high)
;                                     (FStar.UInt128.vec64 a.low))
;                                 (FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                     (FStar.UInt128.vec64 b.low)) ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt128.vec128 a ==
;                                   FStar.Seq.Base.append (FStar.UInt128.vec64 a.high)
;                                     (FStar.UInt128.vec64 a.low) ==>
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.UInt128.vec128 b ==
;                                       FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                         (FStar.UInt128.vec64 b.low) ==>
;                                       FStar.UInt128.vec128 any_result ==
;                                       FStar.BitVector.logxor_vec (FStar.UInt128.vec128 a)
;                                         (FStar.UInt128.vec128 b) /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.UInt128.vec128 any_result ==
;                                           FStar.BitVector.logxor_vec (FStar.UInt128.vec128 a)
;                                             (FStar.UInt128.vec128 b) ==>
;                                           (forall (any_result: FStar.UInt128.t).
;                                               any_result ==
;                                               FStar.UInt128.Mkuint128
;                                                 (FStar.UInt64.logxor a.low b.low)
;                                                 (FStar.UInt64.logxor a.high b.high) ==>
;                                               (forall (return_val: FStar.UInt128.t).
;                                                   return_val == any_result ==> p return_val)))))))))
;           ))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt.logxor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logxor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           pure_result ==
;           FStar.UInt128.Mkuint128 (FStar.UInt64.logxor a.low b.low)
;             (FStar.UInt64.logxor a.high b.high) ==>
;           (forall (return_val: FStar.UInt128.t). return_val == pure_result ==> p return_val)))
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
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(433,59-443,3); use=FStar.UInt128.fst(433,59-443,3)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.UInt128.t Dummy_value))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(433,59-443,3)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(433,21-433,22)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(433,59-443,3)
            (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(433,59-443,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.int)
               ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fst(433,59-443,3)
               (= (FStar.UInt128.n Dummy_value) @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(433,59-443,3)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Tm_type U_zero))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.UInt128.fst(433,59-443,3)
                  (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(433,21-433,22)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(433,59-443,3)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(433,59-443,3)
                   (Prims.hasEq U_zero (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(433,59-443,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fst(433,21-433,55); use=FStar.UInt128.fst(433,59-443,3)
               (or
                label_4
                ;; def=FStar.UInt128.fst(433,21-433,55); use=FStar.UInt128.fst(433,59-443,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logxor (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(434,22-434,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(192,21-192,44); use=FStar.UInt128.fst(434,22-434,28)
              (=
               (FStar.UInt.logxor
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x1)))
               (FStar.UInt64.v @x3))
              ;; def=FStar.UInt128.fst(114,24-434,40); use=FStar.UInt128.fst(433,59-443,3)
              (=
               (FStar.UInt64.logxor
                (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                (FStar.UInt128.__proj__Mkuint128__item__low @x1))
               @x3))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(435,13-435,19)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(192,21-192,44); use=FStar.UInt128.fst(435,13-435,19)
                 (=
                  (FStar.UInt.logxor
                   (BoxInt 64)
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                  (FStar.UInt64.v @x4))
                 ;; def=FStar.UInt128.fst(114,36-435,33); use=FStar.UInt128.fst(433,59-443,3)
                 (=
                  (FStar.UInt64.logxor
                   (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                   (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(433,59-443,3)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt128.uint128)
                    ;; def=FStar.UInt128.fst(434,6-435,33); use=FStar.UInt128.fst(434,6-435,33)
                    (=
                     (FStar.UInt128.Mkuint128
                      (FStar.UInt64.logxor
                       (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                      (FStar.UInt64.logxor
                       (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                     @x5))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(436,2-436,10)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.unit)
                       ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(436,2-436,10)
                       (=
                        (FStar.UInt128.vec128 @x5)
                        (FStar.Seq.Base.append
                         U_zero
                         Prims.bool
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(437,2-437,8)
                      (and
                       ;; def=FStar.UInt128.fst(437,9-437,62); use=FStar.UInt128.fst(437,2-437,8)
                       (or
                        label_5
                        ;; def=FStar.UInt128.fst(437,9-437,62); use=FStar.UInt128.fst(437,2-437,8)
                        (=
                         (FStar.UInt128.vec128 @x5)
                         (FStar.Seq.Base.append
                          U_zero
                          Prims.bool
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(437,2-437,8)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.unit)
                           ;; def=FStar.UInt128.fst(437,9-437,62); use=FStar.UInt128.fst(437,2-437,8)
                           (=
                            (FStar.UInt128.vec128 @x5)
                            (FStar.Seq.Base.append
                             U_zero
                             Prims.bool
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(438,2-438,19)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=FStar.UInt128.fst(425,8-426,72); use=FStar.UInt128.fst(438,2-438,19)
                              (=
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logxor_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                                (FStar.BitVector.logxor_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))
                               (FStar.BitVector.logxor_vec
                                (BoxInt 128)
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0)))
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(440,2-440,10)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.unit)
                                 ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(440,2-440,10)
                                 (=
                                  (FStar.UInt128.vec128 @x0)
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__low @x0)))))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(441,2-441,10)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 Prims.unit)
                                    ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(441,2-441,10)
                                    (=
                                     (FStar.UInt128.vec128 @x1)
                                     (FStar.Seq.Base.append
                                      U_zero
                                      Prims.bool
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__low @x1)))))
                                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(442,2-442,8)
                                   (and
                                    ;; def=FStar.UInt128.fst(442,9-442,58); use=FStar.UInt128.fst(442,2-442,8)
                                    (or
                                     label_6
                                     ;; def=FStar.UInt128.fst(442,9-442,58); use=FStar.UInt128.fst(442,2-442,8)
                                     (=
                                      (FStar.UInt128.vec128 @x5)
                                      (FStar.BitVector.logxor_vec
                                       (BoxInt 128)
                                       (FStar.UInt128.vec128 @x0)
                                       (FStar.UInt128.vec128 @x1))))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(442,2-442,8)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.unit)
                                        ;; def=FStar.UInt128.fst(442,9-442,58); use=FStar.UInt128.fst(442,2-442,8)
                                        (=
                                         (FStar.UInt128.vec128 @x5)
                                         (FStar.BitVector.logxor_vec
                                          (BoxInt 128)
                                          (FStar.UInt128.vec128 @x0)
                                          (FStar.UInt128.vec128 @x1))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(433,59-443,3)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 (FStar.UInt128.t Dummy_value))
                                           ;; def=FStar.UInt128.fst(431,27-443,3); use=FStar.UInt128.fst(433,59-443,3)
                                           (=
                                            @x12
                                            (FStar.UInt128.Mkuint128
                                             (FStar.UInt64.logxor
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                                             (FStar.UInt64.logxor
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
                                          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (FStar.UInt128.t Dummy_value))
                                              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                              (= @x13 @x12))
                                             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                             (Valid
                                              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                              (ApplyTT @x2 @x13)))
                                            :qid @query.16)))
                                         :qid @query.15)))
                                      :qid @query.14))))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))
         :qid @query.4))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(433,59-443,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_7 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fsti(72,21-72,46); use=FStar.UInt128.fst(433,59-443,3)
               (or
                label_8
                ;; def=FStar.UInt128.fsti(72,21-72,46); use=FStar.UInt128.fst(433,59-443,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logxor
                  (FStar.UInt128.n Dummy_value)
                  (FStar.UInt128.v @x0)
                  (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(433,59-443,3)
                (ApplyTT @x2 @x3)))
             :qid @query.18)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(433,59-443,3)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fst(433,21-433,55); use=FStar.UInt128.fst(433,59-443,3)
              (=
               (FStar.UInt128.v @x3)
               (FStar.UInt.logxor (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))
              ;; def=FStar.UInt128.fst(433,59-443,3); use=FStar.UInt128.fst(433,59-443,3)
              (=
               @x3
               (FStar.UInt128.Mkuint128
                (FStar.UInt64.logxor
                 (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                (FStar.UInt64.logxor
                 (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt128.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x4 @x3))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x2 @x4)))
               :qid @query.20)))
            :qid @query.19)))
         :qid @query.17))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logxor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n1: Prims.pos) (n2: Prims.pos).
;     (n1 > 0 ==> n1 >= 0) /\
;     (forall (a1: FStar.BitVector.bv_t n1).
;         (n1 > 0 ==> n1 >= 0) /\
;         (forall (b1: FStar.BitVector.bv_t n1).
;             (n2 > 0 ==> n2 >= 0) /\
;             (forall (a2: FStar.BitVector.bv_t n2).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n2 > 0 ==> n2 >= 0)))) /\
; (forall (n1: Prims.pos)
;     (n2: Prims.pos)
;     (a1: FStar.BitVector.bv_t n1)
;     (b1: FStar.BitVector.bv_t n1)
;     (a2: FStar.BitVector.bv_t n2)
;     (b2: FStar.BitVector.bv_t n2)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logor_vec_append’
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
   ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
   (and
    ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
       ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(445,52-445,54)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,52-445,54)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,52-445,54)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
        (forall ((@x2 Term))
         (! (implies
           (HasType @x2 (FStar.BitVector.bv_t @x0))
           ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(445,52-445,54)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,52-445,54)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,52-445,54)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.BitVector.bv_t @x0))
               ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(445,72-445,74)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,72-445,74)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,72-445,74)
                  (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (FStar.BitVector.bv_t @x1))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(445,72-445,74)
                    (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,72-445,74)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(445,72-445,74)
                    (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt128.fst(445,0-447,70); use=FStar.UInt128.fst(445,0-447,70)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        (HasType @x2 (FStar.BitVector.bv_t @x0))
        (HasType @x3 (FStar.BitVector.bv_t @x0))
        (HasType @x4 (FStar.BitVector.bv_t @x1))
        (HasType @x5 (FStar.BitVector.bv_t @x1))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(446,8-447,70)
       (and
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(447,22-447,31)
        (or
         label_5
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(447,22-447,31)
         (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(446,8-447,70)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.pos)
            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(446,8-447,70)
            (= @x7 (Prims.op_Addition @x0 @x1)))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(446,8-447,70)
           (and
            ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(447,32-447,50)
            (or
             label_6
             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(447,32-447,50)
             (=
              (FStar.Seq.Base.length
               U_zero
               Prims.bool
               (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
              (Prims.op_Addition @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(446,8-447,70)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(446,8-447,70)
                (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(447,51-447,69)
               (or
                label_7
                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(447,51-447,69)
                (=
                 (FStar.Seq.Base.length
                  U_zero
                  Prims.bool
                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                 (Prims.op_Addition @x0 @x1))))
              :qid @query.6))))
          :qid @query.5))))
      :qid @query.4))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logor_vec_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logor_vec.fuel_instrumented (Fuel Term Term Term) Term)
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
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5d813adcd75d07c864177cb0d34d2045 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(449,6-449,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5d813adcd75d07c864177cb0d34d2045))
  :named refinement_kinding_Tm_refine_5d813adcd75d07c864177cb0d34d2045))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(449,6-449,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(178,33-178,46); use=FStar.UInt128.fst(449,6-449,20)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.logor_vec @x2 @x3 @x4)
          (FStar.BitVector.logor_vec @x5 @x6 @x7)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5d813adcd75d07c864177cb0d34d2045))
  :named refinement_interpretation_Tm_refine_5d813adcd75d07c864177cb0d34d2045))
; haseq for Tm_refine_5d813adcd75d07c864177cb0d34d2045
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(449,6-449,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5d813adcd75d07c864177cb0d34d2045))
  :named haseqTm_refine_5d813adcd75d07c864177cb0d34d2045))
; Encoding query formula : forall (n1: Prims.pos)
;   (n2: Prims.pos)
;   (a1: FStar.BitVector.bv_t n1)
;   (b1: FStar.BitVector.bv_t n1)
;   (a2: FStar.BitVector.bv_t n2)
;   (b2: FStar.BitVector.bv_t n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.append (FStar.BitVector.logor_vec a1 b1) (FStar.BitVector.logor_vec a2 b2) ==
;         FStar.BitVector.logor_vec (FStar.Seq.Base.append a1 a2) (FStar.Seq.Base.append b1 b2) ==>
;         p pure_result) ==>
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             FStar.Seq.Base.length (FStar.Seq.Base.append b1 b2) = n1 + n2 /\
;             (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                 return_val == FStar.Seq.Base.append b1 b2 ==>
;                 (forall (any_result: FStar.BitVector.bv_t (n1 + n2)).
;                     FStar.BitVector.logor_vec (FStar.Seq.Base.append a1 a2)
;                       (FStar.Seq.Base.append b1 b2) ==
;                     any_result ==>
;                     (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                         return_val ==
;                         FStar.BitVector.logor_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==>
;                         FStar.BitVector.logor_vec (FStar.Seq.Base.append a1 a2)
;                           (FStar.Seq.Base.append b1 b2) ==
;                         return_val ==>
;                         FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logor_vec a1
;                                   b1)
;                               (FStar.BitVector.logor_vec a2 b2)) =
;                         FStar.Seq.Base.length (FStar.BitVector.logor_vec (FStar.Seq.Base.append a1
;                                   a2)
;                               (FStar.Seq.Base.append b1 b2)) /\
;                         (forall (i:
;                             Prims.nat
;                               { i <
;                                 FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.logor_vec
;                                           a1
;                                           b1)
;                                       (FStar.BitVector.logor_vec a2 b2)) }).
;                             {:pattern
; 
;                               FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logor_vec
;                                         a1
;                                         b1)
;                                     (FStar.BitVector.logor_vec a2 b2))
;                                 i;
;                               FStar.Seq.Base.index (FStar.BitVector.logor_vec (FStar.Seq.Base.append
;                                         a1
;                                         a2)
;                                     (FStar.Seq.Base.append b1 b2))
;                                 i}
;                             FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.logor_vec a1
;                                       b1)
;                                   (FStar.BitVector.logor_vec a2 b2))
;                               i ==
;                             FStar.Seq.Base.index (FStar.BitVector.logor_vec (FStar.Seq.Base.append a1
;                                       a2)
;                                   (FStar.Seq.Base.append b1 b2))
;                               i) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.BitVector.logor_vec a1
;                                       b1)
;                                   (FStar.BitVector.logor_vec a2 b2))
;                               (FStar.BitVector.logor_vec (FStar.Seq.Base.append a1 a2)
;                                   (FStar.Seq.Base.append b1 b2)) ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logor_vec_append’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.BitVector.bv_t @x0))
       (HasType @x3 (FStar.BitVector.bv_t @x0))
       (HasType @x4 (FStar.BitVector.bv_t @x1))
       (HasType @x5 (FStar.BitVector.bv_t @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(449,2-450,84)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.UInt128.fst(446,8-447,70); use=FStar.UInt128.fst(449,2-450,84)
              (or
               label_2
               ;; def=FStar.UInt128.fst(446,8-447,70); use=FStar.UInt128.fst(449,2-450,84)
               (=
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.BitVector.logor_vec @x0 @x2 @x3)
                 (FStar.BitVector.logor_vec @x1 @x4 @x5))
                (FStar.BitVector.logor_vec
                 (Prims.op_Addition @x0 @x1)
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,2-450,84)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,2-450,84)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,2-450,84)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,2-450,84)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(449,2-450,84)
         (and
          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(450,36-450,45)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(450,36-450,45)
           (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(449,2-450,84)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.pos)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(449,2-450,84)
              (= @x7 (Prims.op_Addition @x0 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(449,2-450,84)
             (and
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(450,46-450,64)
              (or
               label_4
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(450,46-450,64)
               (=
                (FStar.Seq.Base.length
                 U_zero
                 Prims.bool
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4))
                (Prims.op_Addition @x0 @x1)))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(449,2-450,84)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(449,2-450,84)
                  (= @x8 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(449,2-450,84)
                 (and
                  ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(450,65-450,83)
                  (or
                   label_5
                   ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(450,65-450,83)
                   (=
                    (FStar.Seq.Base.length
                     U_zero
                     Prims.bool
                     (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                    (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(449,2-450,84)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(449,2-450,84)
                      (= @x9 (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(449,2-450,84)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                         ;; def=FStar.BitVector.fsti(67,48-67,56); use=FStar.UInt128.fst(450,21-450,84)
                         (=
                          (FStar.BitVector.logor_vec
                           (Prims.op_Addition @x0 @x1)
                           (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                           (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                          @x10))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(449,2-450,84)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(449,2-450,84)
                            (=
                             @x11
                             (FStar.BitVector.logor_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))
                            ;; def=FStar.Seq.Base.fsti(176,43-176,45); use=FStar.UInt128.fst(449,2-450,84)
                            (=
                             (FStar.BitVector.logor_vec
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                              (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                             @x11))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(449,6-449,20)
                           (and
                            ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(449,6-449,20)
                            (or
                             label_6
                             ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(449,6-449,20)
                             (=
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logor_vec @x0 @x2 @x3)
                                (FStar.BitVector.logor_vec @x1 @x4 @x5)))
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               (FStar.BitVector.logor_vec
                                (Prims.op_Addition @x0 @x1)
                                (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                            ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.UInt128.fst(449,6-449,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType
                                @x12
                                (Tm_refine_5d813adcd75d07c864177cb0d34d2045 @x0 @x2 @x3 @x1 @x4 @x5))
                               ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(449,6-449,20)
                               (or
                                label_7
                                ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(449,6-449,20)
                                (=
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logor_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logor_vec @x1 @x4 @x5))
                                  @x12)
                                 (FStar.Seq.Base.index
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logor_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                  @x12))))
                              :pattern
                               ((FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.Seq.Base.append
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x2 @x3)
                                  (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x1 @x4 @x5))
                                 @x12)
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.BitVector.logor_vec.fuel_instrumented
                                  ZFuel
                                  (Prims.op_Addition @x0 @x1)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                  (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5))
                                 @x12))
                              :qid @query.8))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(449,6-449,20)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(449,6-449,20)
                                (Valid
                                 ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(449,6-449,20)
                                 (FStar.Seq.Base.equal
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.BitVector.logor_vec @x0 @x2 @x3)
                                   (FStar.BitVector.logor_vec @x1 @x4 @x5))
                                  (FStar.BitVector.logor_vec
                                   (Prims.op_Addition @x0 @x1)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x2 @x4)
                                   (FStar.Seq.Base.append U_zero Prims.bool @x3 @x5)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,6-449,20)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(449,6-449,20)
                                (ApplyTT @x6 @x12)))
                              :qid @query.9))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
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

; QUERY ID: (FStar.UInt128.logor_vec_append, 2)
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
; Encoding query formula : forall (n1: Prims.pos) (n2: Prims.pos).
;   (n1 > 0 ==> n1 >= 0) /\
;   (forall (a1: FStar.BitVector.bv_t n1).
;       (n1 > 0 ==> n1 >= 0) /\
;       (forall (b1: FStar.BitVector.bv_t n1).
;           (n2 > 0 ==> n2 >= 0) /\
;           (forall (a2: FStar.BitVector.bv_t n2).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n2 > 0 ==> n2 >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logor_vec_append’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(449,2-450,84)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(448,22-448,24)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(449,2-450,84)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.BitVector.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(449,2-450,84)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(448,22-448,24)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(449,2-450,84)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.BitVector.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(449,2-450,84)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(448,26-448,28)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(449,2-450,84)
                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.BitVector.bv_t @x1))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(449,2-450,84)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(448,26-448,28)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(449,2-450,84)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.logor_vec_append, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t) (r: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==> FStar.UInt128.n > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.logor’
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
   ;; def=FStar.UInt128.fsti(74,0-76,47); use=FStar.UInt128.fsti(74,0-76,47)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt128.t Dummy_value))
       (HasType @x1 (FStar.UInt128.t Dummy_value))
       (HasType @x2 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(74,13-74,31)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(76,21-76,22)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(74,13-74,31)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(74,13-74,31)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(74,13-74,31)
           (= (FStar.UInt128.n Dummy_value) @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(74,13-74,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fsti(74,13-74,31)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(76,35-76,36)
             (or
              label_2
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(74,13-74,31)
              (> (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.logor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.logor (Term Term Term) Term)
(declare-fun FStar.UInt64.logor (Term Term) Term)
(declare-fun Tm_refine_6913af387cf2f30da0961ac60666f00f (Term Term) Term)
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
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.logor; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(195,29-195,30); use=FStar.UInt64.fsti(195,29-195,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6913af387cf2f30da0961ac60666f00f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6913af387cf2f30da0961ac60666f00f))
  :named refinement_kinding_Tm_refine_6913af387cf2f30da0961ac60666f00f))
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
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (b: FStar.UInt128.t).
;   (forall (r: FStar.UInt128.t).
;       (* - Could not prove post-condition *)
;       FStar.UInt128.n >= 0 /\
;       (forall (any_result: Prims.int).
;           FStar.UInt128.n == any_result ==>
;           (forall (any_result: Type0).
;               FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;               Prims.hasEq (FStar.UInt.uint_t FStar.UInt128.n)))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.logor (FStar.UInt64.v a.low) (FStar.UInt64.v b.low) ==
;           FStar.UInt64.v pure_result ==>
;           FStar.UInt64.logor a.low b.low == pure_result ==>
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt.logor (FStar.UInt64.v a.high) (FStar.UInt64.v b.high) ==
;               FStar.UInt64.v pure_result ==>
;               FStar.UInt64.logor a.high b.high == pure_result ==>
;               (forall (any_result: FStar.UInt128.uint128).
;                   FStar.UInt128.Mkuint128 (FStar.UInt64.logor a.low b.low)
;                     (FStar.UInt64.logor a.high b.high) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) ==>
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.UInt128.vec128 any_result ==
;                           FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                             (FStar.UInt128.vec64 any_result.low) ==>
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.append (FStar.BitVector.logor_vec (FStar.UInt128.vec64 a
;                                           .high)
;                                     (FStar.UInt128.vec64 b.high))
;                                 (FStar.BitVector.logor_vec (FStar.UInt128.vec64 a.low)
;                                     (FStar.UInt128.vec64 b.low)) ==
;                               FStar.BitVector.logor_vec (FStar.Seq.Base.append (FStar.UInt128.vec64 a
;                                           .high)
;                                     (FStar.UInt128.vec64 a.low))
;                                 (FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                     (FStar.UInt128.vec64 b.low)) ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt128.vec128 a ==
;                                   FStar.Seq.Base.append (FStar.UInt128.vec64 a.high)
;                                     (FStar.UInt128.vec64 a.low) ==>
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.UInt128.vec128 b ==
;                                       FStar.Seq.Base.append (FStar.UInt128.vec64 b.high)
;                                         (FStar.UInt128.vec64 b.low) ==>
;                                       FStar.UInt128.vec128 any_result ==
;                                       FStar.BitVector.logor_vec (FStar.UInt128.vec128 a)
;                                         (FStar.UInt128.vec128 b) /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.UInt128.vec128 any_result ==
;                                           FStar.BitVector.logor_vec (FStar.UInt128.vec128 a)
;                                             (FStar.UInt128.vec128 b) ==>
;                                           (forall (any_result: FStar.UInt128.t).
;                                               any_result ==
;                                               FStar.UInt128.Mkuint128
;                                                 (FStar.UInt64.logor a.low b.low)
;                                                 (FStar.UInt64.logor a.high b.high) ==>
;                                               (forall (return_val: FStar.UInt128.t).
;                                                   return_val == any_result ==> p return_val)))))))))
;           ))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt.logor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.logor (FStar.UInt128.v a) (FStar.UInt128.v b) ==>
;           pure_result ==
;           FStar.UInt128.Mkuint128 (FStar.UInt64.logor a.low b.low)
;             (FStar.UInt64.logor a.high b.high) ==>
;           (forall (return_val: FStar.UInt128.t). return_val == pure_result ==> p return_val)))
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
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(454,58-464,3); use=FStar.UInt128.fst(454,58-464,3)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.UInt128.t Dummy_value))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(454,58-464,3)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(454,21-454,22)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(454,58-464,3)
            (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(454,58-464,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.int)
               ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fst(454,58-464,3)
               (= (FStar.UInt128.n Dummy_value) @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(454,58-464,3)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Tm_type U_zero))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.UInt128.fst(454,58-464,3)
                  (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x4))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(454,21-454,22)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(454,58-464,3)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(454,58-464,3)
                   (Prims.hasEq U_zero (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(454,58-464,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fst(454,21-454,54); use=FStar.UInt128.fst(454,58-464,3)
               (or
                label_4
                ;; def=FStar.UInt128.fst(454,21-454,54); use=FStar.UInt128.fst(454,58-464,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logor (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(455,22-455,27)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(197,21-197,43); use=FStar.UInt128.fst(455,22-455,27)
              (=
               (FStar.UInt.logor
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x1)))
               (FStar.UInt64.v @x3))
              ;; def=FStar.UInt128.fst(114,24-455,39); use=FStar.UInt128.fst(454,58-464,3)
              (=
               (FStar.UInt64.logor
                (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                (FStar.UInt128.__proj__Mkuint128__item__low @x1))
               @x3))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(456,23-456,28)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(197,21-197,43); use=FStar.UInt128.fst(456,23-456,28)
                 (=
                  (FStar.UInt.logor
                   (BoxInt 64)
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                  (FStar.UInt64.v @x4))
                 ;; def=FStar.UInt128.fst(114,36-456,42); use=FStar.UInt128.fst(454,58-464,3)
                 (=
                  (FStar.UInt64.logor
                   (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                   (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(454,58-464,3)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.UInt128.uint128)
                    ;; def=FStar.UInt128.fst(455,6-456,42); use=FStar.UInt128.fst(455,6-456,42)
                    (=
                     (FStar.UInt128.Mkuint128
                      (FStar.UInt64.logor
                       (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                      (FStar.UInt64.logor
                       (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                       (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                     @x5))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(457,2-457,10)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.unit)
                       ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(457,2-457,10)
                       (=
                        (FStar.UInt128.vec128 @x5)
                        (FStar.Seq.Base.append
                         U_zero
                         Prims.bool
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(458,2-458,8)
                      (and
                       ;; def=FStar.UInt128.fst(458,9-458,62); use=FStar.UInt128.fst(458,2-458,8)
                       (or
                        label_5
                        ;; def=FStar.UInt128.fst(458,9-458,62); use=FStar.UInt128.fst(458,2-458,8)
                        (=
                         (FStar.UInt128.vec128 @x5)
                         (FStar.Seq.Base.append
                          U_zero
                          Prims.bool
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(458,2-458,8)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.unit)
                           ;; def=FStar.UInt128.fst(458,9-458,62); use=FStar.UInt128.fst(458,2-458,8)
                           (=
                            (FStar.UInt128.vec128 @x5)
                            (FStar.Seq.Base.append
                             U_zero
                             Prims.bool
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x5))
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x5)))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(459,2-459,18)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=FStar.UInt128.fst(446,8-447,70); use=FStar.UInt128.fst(459,2-459,18)
                              (=
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logor_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1)))
                                (FStar.BitVector.logor_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))
                               (FStar.BitVector.logor_vec
                                (BoxInt 128)
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0)))
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x1))))))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(461,2-461,10)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.unit)
                                 ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(461,2-461,10)
                                 (=
                                  (FStar.UInt128.vec128 @x0)
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__low @x0)))))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(462,2-462,10)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 Prims.unit)
                                    ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(462,2-462,10)
                                    (=
                                     (FStar.UInt128.vec128 @x1)
                                     (FStar.Seq.Base.append
                                      U_zero
                                      Prims.bool
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__high @x1))
                                      (FStar.UInt128.vec64
                                       (FStar.UInt128.__proj__Mkuint128__item__low @x1)))))
                                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(463,2-463,8)
                                   (and
                                    ;; def=FStar.UInt128.fst(463,9-463,57); use=FStar.UInt128.fst(463,2-463,8)
                                    (or
                                     label_6
                                     ;; def=FStar.UInt128.fst(463,9-463,57); use=FStar.UInt128.fst(463,2-463,8)
                                     (=
                                      (FStar.UInt128.vec128 @x5)
                                      (FStar.BitVector.logor_vec
                                       (BoxInt 128)
                                       (FStar.UInt128.vec128 @x0)
                                       (FStar.UInt128.vec128 @x1))))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(463,2-463,8)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.unit)
                                        ;; def=FStar.UInt128.fst(463,9-463,57); use=FStar.UInt128.fst(463,2-463,8)
                                        (=
                                         (FStar.UInt128.vec128 @x5)
                                         (FStar.BitVector.logor_vec
                                          (BoxInt 128)
                                          (FStar.UInt128.vec128 @x0)
                                          (FStar.UInt128.vec128 @x1))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(454,58-464,3)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 (FStar.UInt128.t Dummy_value))
                                           ;; def=FStar.UInt128.fst(452,26-464,3); use=FStar.UInt128.fst(454,58-464,3)
                                           (=
                                            @x12
                                            (FStar.UInt128.Mkuint128
                                             (FStar.UInt64.logor
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                                             (FStar.UInt64.logor
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                                              (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
                                          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (FStar.UInt128.t Dummy_value))
                                              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                              (= @x13 @x12))
                                             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                             (Valid
                                              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                              (ApplyTT @x2 @x13)))
                                            :qid @query.16)))
                                         :qid @query.15)))
                                      :qid @query.14))))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))
         :qid @query.4))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(454,58-464,3)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_7 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fsti(76,21-76,45); use=FStar.UInt128.fst(454,58-464,3)
               (or
                label_8
                ;; def=FStar.UInt128.fsti(76,21-76,45); use=FStar.UInt128.fst(454,58-464,3)
                (=
                 (FStar.UInt128.v @x3)
                 (FStar.UInt.logor
                  (FStar.UInt128.n Dummy_value)
                  (FStar.UInt128.v @x0)
                  (FStar.UInt128.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(454,58-464,3)
                (ApplyTT @x2 @x3)))
             :qid @query.18)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(454,58-464,3)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fst(454,21-454,54); use=FStar.UInt128.fst(454,58-464,3)
              (=
               (FStar.UInt128.v @x3)
               (FStar.UInt.logor (BoxInt 128) (FStar.UInt128.v @x0) (FStar.UInt128.v @x1)))
              ;; def=FStar.UInt128.fst(454,58-464,3); use=FStar.UInt128.fst(454,58-464,3)
              (=
               @x3
               (FStar.UInt128.Mkuint128
                (FStar.UInt64.logor
                 (FStar.UInt128.__proj__Mkuint128__item__low @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__low @x1))
                (FStar.UInt64.logor
                 (FStar.UInt128.__proj__Mkuint128__item__high @x0)
                 (FStar.UInt128.__proj__Mkuint128__item__high @x1)))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt128.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x4 @x3))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x2 @x4)))
               :qid @query.20)))
            :qid @query.19)))
         :qid @query.17))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.logor, 2)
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

; Encoding query formula : (forall (n1: Prims.pos) (n2: Prims.pos).
;     (n1 > 0 ==> n1 >= 0) /\
;     (forall (a1: FStar.BitVector.bv_t n1).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n2 > 0 ==> n2 >= 0)) /\
; (forall (n1: Prims.pos)
;     (n2: Prims.pos)
;     (a1: FStar.BitVector.bv_t n1)
;     (a2: FStar.BitVector.bv_t n2)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==> FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.lognot_vec_append’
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
   ;; def=FStar.UInt128.fst(466,0-468,52); use=FStar.UInt128.fst(466,0-468,52)
   (and
    ;; def=FStar.UInt128.fst(466,0-468,52); use=FStar.UInt128.fst(466,0-468,52)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
       ;; def=FStar.UInt128.fst(466,0-468,52); use=FStar.UInt128.fst(466,0-468,52)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(466,50-466,52)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(466,50-466,52)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(466,50-466,52)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt128.fst(466,0-468,52); use=FStar.UInt128.fst(466,0-468,52)
        (forall ((@x2 Term))
         (! (implies
           (and
            (HasType @x2 (FStar.BitVector.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(466,67-466,69)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(466,67-466,69)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(466,67-466,69)
            (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt128.fst(466,0-468,52); use=FStar.UInt128.fst(466,0-468,52)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        (HasType @x2 (FStar.BitVector.bv_t @x0))
        (HasType @x3 (FStar.BitVector.bv_t @x1))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(467,8-468,52)
       (and
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(468,23-468,32)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(468,23-468,32)
         (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(467,8-468,52)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.pos)
            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(467,8-468,52)
            (= @x5 (Prims.op_Addition @x0 @x1)))
           ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(468,33-468,51)
           (or
            label_4
            ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(468,33-468,51)
            (=
             (FStar.Seq.Base.length
              U_zero
              Prims.bool
              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
             (Prims.op_Addition @x0 @x1))))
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

; QUERY ID: (FStar.UInt128.lognot_vec_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.lognot_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.lognot_vec.fuel_instrumented (Fuel Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8b90a2a910a720b686ffc37f61e0365c (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(470,6-470,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8b90a2a910a720b686ffc37f61e0365c))
  :named refinement_kinding_Tm_refine_8b90a2a910a720b686ffc37f61e0365c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(470,6-470,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(178,33-178,46); use=FStar.UInt128.fst(470,6-470,20)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.lognot_vec @x2 @x3)
          (FStar.BitVector.lognot_vec @x4 @x5)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8b90a2a910a720b686ffc37f61e0365c))
  :named refinement_interpretation_Tm_refine_8b90a2a910a720b686ffc37f61e0365c))
; haseq for Tm_refine_8b90a2a910a720b686ffc37f61e0365c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt128.fst(470,6-470,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8b90a2a910a720b686ffc37f61e0365c))
  :named haseqTm_refine_8b90a2a910a720b686ffc37f61e0365c))
; Encoding query formula : forall (n1: Prims.pos) (n2: Prims.pos) (a1: FStar.BitVector.bv_t n1) (a2: FStar.BitVector.bv_t n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.append (FStar.BitVector.lognot_vec a1) (FStar.BitVector.lognot_vec a2) ==
;         FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2) ==>
;         p pure_result) ==>
;     n1 + n2 > 0 /\
;     (forall (return_val: Prims.pos).
;         return_val == n1 + n2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append a1 a2) = n1 + n2 /\
;         (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;             return_val == FStar.Seq.Base.append a1 a2 ==>
;             (forall (any_result: FStar.BitVector.bv_t (n1 + n2)).
;                 FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2) == any_result ==>
;                 (forall (return_val: FStar.BitVector.bv_t (n1 + n2)).
;                     return_val == FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2) ==>
;                     FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2) == return_val ==>
;                     FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.lognot_vec a1)
;                           (FStar.BitVector.lognot_vec a2)) =
;                     FStar.Seq.Base.length (FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2)) /\
;                     (forall (i:
;                         Prims.nat
;                           { i <
;                             FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.BitVector.lognot_vec
;                                       a1)
;                                   (FStar.BitVector.lognot_vec a2)) }).
;                         {:pattern
; 
;                           FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.lognot_vec a1
;                                 )
;                                 (FStar.BitVector.lognot_vec a2))
;                             i;
;                           FStar.Seq.Base.index (FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1
;                                     a2))
;                             i}
;                         FStar.Seq.Base.index (FStar.Seq.Base.append (FStar.BitVector.lognot_vec a1)
;                               (FStar.BitVector.lognot_vec a2))
;                           i ==
;                         FStar.Seq.Base.index (FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1
;                                   a2))
;                           i) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.BitVector.lognot_vec a1)
;                               (FStar.BitVector.lognot_vec a2))
;                           (FStar.BitVector.lognot_vec (FStar.Seq.Base.append a1 a2)) ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lognot_vec_append’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.BitVector.bv_t @x0))
       (HasType @x3 (FStar.BitVector.bv_t @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(470,2-471,67)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt128.fst(467,8-468,52); use=FStar.UInt128.fst(470,2-471,67)
              (or
               label_2
               ;; def=FStar.UInt128.fst(467,8-468,52); use=FStar.UInt128.fst(470,2-471,67)
               (=
                (FStar.Seq.Base.append
                 U_zero
                 Prims.bool
                 (FStar.BitVector.lognot_vec @x0 @x2)
                 (FStar.BitVector.lognot_vec @x1 @x3))
                (FStar.BitVector.lognot_vec
                 (Prims.op_Addition @x0 @x1)
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,2-471,67)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,2-471,67)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,2-471,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,2-471,67)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(470,2-471,67)
         (and
          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(471,38-471,47)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(471,38-471,47)
           (> (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(470,2-471,67)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.pos)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(470,2-471,67)
              (= @x5 (Prims.op_Addition @x0 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(470,2-471,67)
             (and
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(471,48-471,66)
              (or
               label_4
               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt128.fst(471,48-471,66)
               (=
                (FStar.Seq.Base.length
                 U_zero
                 Prims.bool
                 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
                (Prims.op_Addition @x0 @x1)))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(470,2-471,67)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(470,2-471,67)
                  (= @x6 (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(470,2-471,67)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                     ;; def=FStar.BitVector.fsti(78,47-78,55); use=FStar.UInt128.fst(471,22-471,67)
                     (=
                      (FStar.BitVector.lognot_vec
                       (Prims.op_Addition @x0 @x1)
                       (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
                      @x7))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(470,2-471,67)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1)))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(470,2-471,67)
                        (=
                         @x8
                         (FStar.BitVector.lognot_vec
                          (Prims.op_Addition @x0 @x1)
                          (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3)))
                        ;; def=FStar.Seq.Base.fsti(176,43-176,45); use=FStar.UInt128.fst(470,2-471,67)
                        (=
                         (FStar.BitVector.lognot_vec
                          (Prims.op_Addition @x0 @x1)
                          (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
                         @x8))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(470,6-470,20)
                       (and
                        ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(470,6-470,20)
                        (or
                         label_5
                         ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt128.fst(470,6-470,20)
                         (=
                          (FStar.Seq.Base.length
                           U_zero
                           Prims.bool
                           (FStar.Seq.Base.append
                            U_zero
                            Prims.bool
                            (FStar.BitVector.lognot_vec @x0 @x2)
                            (FStar.BitVector.lognot_vec @x1 @x3)))
                          (FStar.Seq.Base.length
                           U_zero
                           Prims.bool
                           (FStar.BitVector.lognot_vec
                            (Prims.op_Addition @x0 @x1)
                            (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3)))))
                        ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.UInt128.fst(470,6-470,20)
                        (forall ((@x9 Term))
                         (! (implies
                           (HasType @x9 (Tm_refine_8b90a2a910a720b686ffc37f61e0365c @x0 @x2 @x1 @x3))
                           ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(470,6-470,20)
                           (or
                            label_6
                            ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt128.fst(470,6-470,20)
                            (=
                             (FStar.Seq.Base.index
                              U_zero
                              Prims.bool
                              (FStar.Seq.Base.append
                               U_zero
                               Prims.bool
                               (FStar.BitVector.lognot_vec @x0 @x2)
                               (FStar.BitVector.lognot_vec @x1 @x3))
                              @x9)
                             (FStar.Seq.Base.index
                              U_zero
                              Prims.bool
                              (FStar.BitVector.lognot_vec
                               (Prims.op_Addition @x0 @x1)
                               (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
                              @x9))))
                          :pattern
                           ((FStar.Seq.Base.index
                             U_zero
                             Prims.bool
                             (FStar.Seq.Base.append
                              U_zero
                              Prims.bool
                              (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x2)
                              (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x1 @x3))
                             @x9)
                            (FStar.Seq.Base.index
                             U_zero
                             Prims.bool
                             (FStar.BitVector.lognot_vec.fuel_instrumented
                              ZFuel
                              (Prims.op_Addition @x0 @x1)
                              (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3))
                             @x9))
                          :qid @query.7))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(470,6-470,20)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Prims.unit)
                            ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(470,6-470,20)
                            (Valid
                             ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt128.fst(470,6-470,20)
                             (FStar.Seq.Base.equal
                              U_zero
                              Prims.bool
                              (FStar.Seq.Base.append
                               U_zero
                               Prims.bool
                               (FStar.BitVector.lognot_vec @x0 @x2)
                               (FStar.BitVector.lognot_vec @x1 @x3))
                              (FStar.BitVector.lognot_vec
                               (Prims.op_Addition @x0 @x1)
                               (FStar.Seq.Base.append U_zero Prims.bool @x2 @x3)))))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,6-470,20)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(470,6-470,20)
                            (ApplyTT @x4 @x9)))
                          :qid @query.8))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.lognot_vec_append, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.pos) (n2: Prims.pos).
;   (n1 > 0 ==> n1 >= 0) /\
;   (forall (a1: FStar.BitVector.bv_t n1).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n2 > 0 ==> n2 >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lognot_vec_append’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(470,2-471,67)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(469,23-469,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(470,2-471,67)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.BitVector.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(470,2-471,67)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(469,27-469,29)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(470,2-471,67)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.lognot_vec_append, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (r: FStar.UInt128.t).
;   (* - Could not prove post-condition *)
;   FStar.UInt128.n >= 0 /\
;   (forall (any_result: Prims.int).
;       FStar.UInt128.n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t FStar.UInt128.n == any_result ==> FStar.UInt128.n > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.lognot’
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
   ;; def=FStar.UInt128.fsti(78,0-80,42); use=FStar.UInt128.fsti(78,0-80,42)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fsti(78,14-78,25)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(80,21-80,22)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fsti(78,14-78,25)
        (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(78,14-78,25)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.int)
           ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fsti(78,14-78,25)
           (= (FStar.UInt128.n Dummy_value) @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fsti(78,14-78,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=FStar.UInt128.fsti(78,14-78,25)
              (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x3))
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(80,36-80,37)
             (or
              label_2
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fsti(78,14-78,25)
              (> (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.lognot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lognot (Term Term) Term)
(declare-fun FStar.UInt64.lognot (Term) Term)
(declare-fun Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 (Term) Term)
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
; haseq for Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1
;;; Fact-ids: Name FStar.UInt64.lognot; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(200,24-200,25); use=FStar.UInt64.fsti(200,24-200,25)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x0))))
    :qid haseqTm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
  :named haseqTm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.lognot; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(200,24-200,25); use=FStar.UInt64.fsti(200,24-200,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(202,21-202,40); use=FStar.UInt64.fsti(202,21-202,40)
      (= (FStar.UInt.lognot (BoxInt 64) (FStar.UInt64.v @x2)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x2)))
    :qid refinement_interpretation_Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
  :named refinement_interpretation_Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.lognot; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(200,24-200,25); use=FStar.UInt64.fsti(200,24-200,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
  :named refinement_kinding_Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1))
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
;;; Fact-ids: Name FStar.UInt64.lognot; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(200,4-200,10); use=FStar.UInt64.fsti(200,4-200,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.lognot @x0) (Tm_refine_d294ad5c8783c9adf54e87f8b3d910d1 @x0)))
    :pattern ((FStar.UInt64.lognot @x0))
    :qid typing_FStar.UInt64.lognot))
  :named typing_FStar.UInt64.lognot))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t).
;   (forall (r: FStar.UInt128.t).
;       (* - Could not prove post-condition *)
;       FStar.UInt128.n >= 0 /\
;       (forall (any_result: Prims.int).
;           FStar.UInt128.n == any_result ==>
;           (forall (any_result: Type0).
;               FStar.UInt.uint_t FStar.UInt128.n == any_result ==>
;               Prims.hasEq (FStar.UInt.uint_t FStar.UInt128.n)))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.lognot (FStar.UInt128.v a) ==> p pure_result) ==>
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.lognot (FStar.UInt64.v a.low) == FStar.UInt64.v pure_result ==>
;           FStar.UInt64.lognot a.low == pure_result ==>
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt.lognot (FStar.UInt64.v a.high) == FStar.UInt64.v pure_result ==>
;               FStar.UInt64.lognot a.high == pure_result ==>
;               (forall (any_result: FStar.UInt128.uint128).
;                   FStar.UInt128.Mkuint128 (FStar.UInt64.lognot a.low) (FStar.UInt64.lognot a.high) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) ==>
;                       FStar.UInt128.vec128 any_result ==
;                       FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                         (FStar.UInt128.vec64 any_result.low) /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.UInt128.vec128 any_result ==
;                           FStar.Seq.Base.append (FStar.UInt128.vec64 any_result.high)
;                             (FStar.UInt128.vec64 any_result.low) ==>
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.append (FStar.BitVector.lognot_vec (FStar.UInt128.vec64
;                                         a.high))
;                                 (FStar.BitVector.lognot_vec (FStar.UInt128.vec64 a.low)) ==
;                               FStar.BitVector.lognot_vec (FStar.Seq.Base.append (FStar.UInt128.vec64
;                                         a.high)
;                                     (FStar.UInt128.vec64 a.low)) ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt128.vec128 a ==
;                                   FStar.Seq.Base.append (FStar.UInt128.vec64 a.high)
;                                     (FStar.UInt128.vec64 a.low) ==>
;                                   FStar.UInt128.vec128 any_result ==
;                                   FStar.BitVector.lognot_vec (FStar.UInt128.vec128 a) /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.UInt128.vec128 any_result ==
;                                       FStar.BitVector.lognot_vec (FStar.UInt128.vec128 a) ==>
;                                       (forall (any_result: FStar.UInt128.t).
;                                           any_result ==
;                                           FStar.UInt128.Mkuint128 (FStar.UInt64.lognot a.low)
;                                             (FStar.UInt64.lognot a.high) ==>
;                                           (forall (return_val: FStar.UInt128.t).
;                                               return_val == any_result ==> p return_val))))))))))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt.lognot (FStar.UInt128.v a) ==> p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result = FStar.UInt.lognot (FStar.UInt128.v a) ==>
;           pure_result ==
;           FStar.UInt128.Mkuint128 (FStar.UInt64.lognot a.low) (FStar.UInt64.lognot a.high) ==>
;           (forall (return_val: FStar.UInt128.t). return_val == pure_result ==> p return_val)))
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
      (HasType @x0 (FStar.UInt128.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(475,53-483,3); use=FStar.UInt128.fst(475,53-483,3)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt128.t Dummy_value))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(475,53-483,3)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(475,21-475,22)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(475,53-483,3)
            (>= (BoxInt_proj_0 (FStar.UInt128.n Dummy_value)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(475,53-483,3)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.UInt128.fst(475,53-483,3)
               (= (FStar.UInt128.n Dummy_value) @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(475,53-483,3)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Tm_type U_zero))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.UInt128.fst(475,53-483,3)
                  (= (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)) @x3))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(475,21-475,22)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(475,53-483,3)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.UInt128.fst(475,53-483,3)
                   (Prims.hasEq U_zero (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(475,53-483,3)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_3 (HasType @x2 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fst(475,21-475,49); use=FStar.UInt128.fst(475,53-483,3)
               (or
                label_4
                ;; def=FStar.UInt128.fst(475,21-475,49); use=FStar.UInt128.fst(475,53-483,3)
                (= (FStar.UInt128.v @x2) (FStar.UInt.lognot (BoxInt 128) (FStar.UInt128.v @x0)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
                (ApplyTT @x1 @x2)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(476,22-476,28)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt64.t Dummy_value))
              ;; def=FStar.UInt64.fsti(202,21-202,40); use=FStar.UInt128.fst(476,22-476,28)
              (=
               (FStar.UInt.lognot
                (BoxInt 64)
                (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0)))
               (FStar.UInt64.v @x2))
              ;; def=FStar.UInt128.fst(114,24-476,34); use=FStar.UInt128.fst(475,53-483,3)
              (= (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__low @x0)) @x2))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(477,23-477,29)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(202,21-202,40); use=FStar.UInt128.fst(477,23-477,29)
                 (=
                  (FStar.UInt.lognot
                   (BoxInt 64)
                   (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0)))
                  (FStar.UInt64.v @x3))
                 ;; def=FStar.UInt128.fst(114,36-477,36); use=FStar.UInt128.fst(475,53-483,3)
                 (= (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__high @x0)) @x3))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(475,53-483,3)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 FStar.UInt128.uint128)
                    ;; def=FStar.UInt128.fst(476,6-477,36); use=FStar.UInt128.fst(476,6-477,36)
                    (=
                     (FStar.UInt128.Mkuint128
                      (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                      (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__high @x0)))
                     @x4))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(478,2-478,10)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(478,2-478,10)
                       (=
                        (FStar.UInt128.vec128 @x4)
                        (FStar.Seq.Base.append
                         U_zero
                         Prims.bool
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x4))
                         (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x4)))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(479,2-479,8)
                      (and
                       ;; def=FStar.UInt128.fst(479,9-479,62); use=FStar.UInt128.fst(479,2-479,8)
                       (or
                        label_5
                        ;; def=FStar.UInt128.fst(479,9-479,62); use=FStar.UInt128.fst(479,2-479,8)
                        (=
                         (FStar.UInt128.vec128 @x4)
                         (FStar.Seq.Base.append
                          U_zero
                          Prims.bool
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x4))
                          (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x4)))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(479,2-479,8)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.unit)
                           ;; def=FStar.UInt128.fst(479,9-479,62); use=FStar.UInt128.fst(479,2-479,8)
                           (=
                            (FStar.UInt128.vec128 @x4)
                            (FStar.Seq.Base.append
                             U_zero
                             Prims.bool
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__high @x4))
                             (FStar.UInt128.vec64 (FStar.UInt128.__proj__Mkuint128__item__low @x4)))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(480,2-480,19)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType @x7 Prims.unit)
                              ;; def=FStar.UInt128.fst(467,8-468,52); use=FStar.UInt128.fst(480,2-480,19)
                              (=
                               (FStar.Seq.Base.append
                                U_zero
                                Prims.bool
                                (FStar.BitVector.lognot_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0)))
                                (FStar.BitVector.lognot_vec
                                 (BoxInt 64)
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0))))
                               (FStar.BitVector.lognot_vec
                                (BoxInt 128)
                                (FStar.Seq.Base.append
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                 (FStar.UInt128.vec64
                                  (FStar.UInt128.__proj__Mkuint128__item__low @x0))))))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(481,2-481,10)
                             (forall ((@x8 Term))
                              (! (implies
                                (and
                                 (HasType @x8 Prims.unit)
                                 ;; def=FStar.UInt128.fst(400,8-400,61); use=FStar.UInt128.fst(481,2-481,10)
                                 (=
                                  (FStar.UInt128.vec128 @x0)
                                  (FStar.Seq.Base.append
                                   U_zero
                                   Prims.bool
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                                   (FStar.UInt128.vec64
                                    (FStar.UInt128.__proj__Mkuint128__item__low @x0)))))
                                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(482,2-482,8)
                                (and
                                 ;; def=FStar.UInt128.fst(482,9-482,47); use=FStar.UInt128.fst(482,2-482,8)
                                 (or
                                  label_6
                                  ;; def=FStar.UInt128.fst(482,9-482,47); use=FStar.UInt128.fst(482,2-482,8)
                                  (=
                                   (FStar.UInt128.vec128 @x4)
                                   (FStar.BitVector.lognot_vec
                                    (BoxInt 128)
                                    (FStar.UInt128.vec128 @x0))))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(482,2-482,8)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Prims.unit)
                                     ;; def=FStar.UInt128.fst(482,9-482,47); use=FStar.UInt128.fst(482,2-482,8)
                                     (=
                                      (FStar.UInt128.vec128 @x4)
                                      (FStar.BitVector.lognot_vec
                                       (BoxInt 128)
                                       (FStar.UInt128.vec128 @x0))))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(475,53-483,3)
                                    (forall ((@x10 Term))
                                     (! (implies
                                       (and
                                        (HasType @x10 (FStar.UInt128.t Dummy_value))
                                        ;; def=FStar.UInt128.fst(473,25-483,3); use=FStar.UInt128.fst(475,53-483,3)
                                        (=
                                         @x10
                                         (FStar.UInt128.Mkuint128
                                          (FStar.UInt64.lognot
                                           (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                                          (FStar.UInt64.lognot
                                           (FStar.UInt128.__proj__Mkuint128__item__high @x0)))))
                                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                       (forall ((@x11 Term))
                                        (! (implies
                                          (and
                                           (HasType @x11 (FStar.UInt128.t Dummy_value))
                                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                           (= @x11 @x10))
                                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                          (Valid
                                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                           (ApplyTT @x1 @x11)))
                                         :qid @query.15)))
                                      :qid @query.14)))
                                   :qid @query.13))))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))
         :qid @query.4))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(475,53-483,3)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_7 (HasType @x2 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fsti(80,21-80,40); use=FStar.UInt128.fst(475,53-483,3)
               (or
                label_8
                ;; def=FStar.UInt128.fsti(80,21-80,40); use=FStar.UInt128.fst(475,53-483,3)
                (=
                 (FStar.UInt128.v @x2)
                 (FStar.UInt.lognot (FStar.UInt128.n Dummy_value) (FStar.UInt128.v @x0)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(475,53-483,3)
                (ApplyTT @x1 @x2)))
             :qid @query.17)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(475,53-483,3)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fst(475,21-475,49); use=FStar.UInt128.fst(475,53-483,3)
              (= (FStar.UInt128.v @x2) (FStar.UInt.lognot (BoxInt 128) (FStar.UInt128.v @x0)))
              ;; def=FStar.UInt128.fst(475,53-483,3); use=FStar.UInt128.fst(475,53-483,3)
              (=
               @x2
               (FStar.UInt128.Mkuint128
                (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                (FStar.UInt64.lognot (FStar.UInt128.__proj__Mkuint128__item__high @x0)))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.UInt128.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x3 @x2))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x1 @x3)))
               :qid @query.19)))
            :qid @query.18)))
         :qid @query.16))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.lognot, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit). FStar.UInt.fits x 128 ==> FStar.UInt.size x FStar.UInt128.n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __uint_to_t’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fsti(92,6-92,12)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=FStar.UInt128.fsti(92,13-92,25); use=FStar.UInt128.fsti(92,6-92,12)
          (BoxBool_proj_0 (FStar.UInt.fits @x0 (BoxInt 128))))
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fsti(93,16-93,17)
         (or
          label_1
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fsti(93,16-93,17)
          (Valid
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fsti(93,16-93,17)
           (FStar.UInt.size @x0 (FStar.UInt128.n Dummy_value)))))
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

; QUERY ID: (FStar.UInt128.__uint_to_t, 1)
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
(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(485,27-485,41); use=FStar.UInt128.fst(485,27-485,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(485,34-485,39)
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

; Encoding query formula : forall (n: Prims.nat) (k: Prims.nat{k > 0}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) k >= 0 /\ k > 0 ==> k <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). n * k % k == 0 ==> p pure_result) ==>
;       n * k >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == n * k ==>
;           (forall (pure_result: Prims.unit).
;               n * k % k == n * k - n * k / k * k ==>
;               (forall (pure_result: Prims.unit).
;                   n * k / k == n ==> (forall (any_result: Prims.unit). p any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_mul_cancel’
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
       ;; def=FStar.UInt128.fst(487,2-489,4); use=FStar.UInt128.fst(487,2-489,4)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(487,2-489,4)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(487,2-489,4)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(486,19-486,20)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(487,2-489,4)
           (not (= @x1 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(487,2-489,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(486,8-486,26); use=FStar.UInt128.fst(487,2-489,4)
               (or
                label_3
                ;; def=FStar.UInt128.fst(486,8-486,26); use=FStar.UInt128.fst(487,2-489,4)
                (= (Prims.op_Modulus (Prims.op_Star @x0 @x1) @x1) (BoxInt 0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(487,2-489,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(487,2-489,4)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(487,2-489,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(487,2-489,4)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(487,2-489,4)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(487,11-487,18)
           (or
            label_4
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(487,11-487,18)
            (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(487,2-489,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(487,2-489,4)
               (= @x3 (Prims.op_Star @x0 @x1)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(487,2-487,10)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.unit)
                  ;; def=FStar.UInt128.fst(209,8-209,32); use=FStar.UInt128.fst(487,2-487,10)
                  (=
                   (Prims.op_Modulus (Prims.op_Star @x0 @x1) @x1)
                   (Prims.op_Subtraction
                    (Prims.op_Star @x0 @x1)
                    (Prims.op_Star (Prims.op_Division (Prims.op_Star @x0 @x1) @x1) @x1))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(488,2-488,16)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(488,2-488,16)
                     (= (Prims.op_Division (Prims.op_Star @x0 @x1) @x1) @x0))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(487,2-489,4)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(487,2-489,4)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(487,2-489,4)
                        (ApplyTT @x2 @x6)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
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

; QUERY ID: (FStar.UInt128.mod_mul_cancel, 1)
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
(declare-fun Tm_refine_ad53f3413fd15db5258446e997071714 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(491,36-491,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ad53f3413fd15db5258446e997071714 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ad53f3413fd15db5258446e997071714 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad53f3413fd15db5258446e997071714))
  :named refinement_kinding_Tm_refine_ad53f3413fd15db5258446e997071714))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(491,36-491,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad53f3413fd15db5258446e997071714 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(491,44-491,52); use=FStar.UInt128.fst(491,44-491,52)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad53f3413fd15db5258446e997071714 @x2)))
    :qid refinement_interpretation_Tm_refine_ad53f3413fd15db5258446e997071714))
  :named refinement_interpretation_Tm_refine_ad53f3413fd15db5258446e997071714))
; haseq for Tm_refine_ad53f3413fd15db5258446e997071714
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(491,36-491,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad53f3413fd15db5258446e997071714 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ad53f3413fd15db5258446e997071714 @x0))))
    :qid haseqTm_refine_ad53f3413fd15db5258446e997071714))
  :named haseqTm_refine_ad53f3413fd15db5258446e997071714))

(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(485,27-485,41); use=FStar.UInt128.fst(496,2-496,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(496,2-496,16)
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
; Encoding query formula : forall (n: Prims.nat) (k1: Prims.nat) (k2: Prims.nat{k2 >= k1}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) Prims.pow2 k1 > 0 ==> Prims.pow2 k1 <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). n * Prims.pow2 k2 % Prims.pow2 k1 == 0 ==> p pure_result) ==>
;       k2 == k2 - k1 + k1 /\
;       (forall (pure_result: Prims.unit).
;           k2 == k2 - k1 + k1 ==>
;           k2 - k1 >= 0 /\
;           (forall (return_val: Prims.nat).
;               return_val == k2 - k1 ==>
;               (forall (pure_result: Prims.unit).
;                   Prims.pow2 (k2 - k1) * Prims.pow2 k1 = Prims.pow2 (k2 - k1 + k1) ==>
;                   k2 - k1 >= 0 /\
;                   (forall (return_val: Prims.nat).
;                       return_val == k2 - k1 ==>
;                       (forall (any_result: Prims.pos).
;                           Prims.pow2 (k2 - k1) == any_result ==>
;                           (forall (return_val: Prims.pos).
;                               return_val == Prims.pow2 (k2 - k1) ==>
;                               Prims.pow2 (k2 - k1) == return_val ==>
;                               (forall (pure_result: Prims.unit).
;                                   n * Prims.pow2 (k2 - k1) * Prims.pow2 k1 =
;                                   n * (Prims.pow2 (k2 - k1) * Prims.pow2 k1) ==>
;                                   k2 - k1 >= 0 /\
;                                   (forall (return_val: Prims.nat).
;                                       return_val == k2 - k1 ==>
;                                       (forall (any_result: Prims.pos).
;                                           Prims.pow2 (k2 - k1) == any_result ==>
;                                           (forall (return_val: Prims.pos).
;                                               return_val == Prims.pow2 (k2 - k1) ==>
;                                               Prims.pow2 (k2 - k1) == return_val ==>
;                                               (forall (any_result: Prims.int).
;                                                   n * Prims.pow2 (k2 - k1) == any_result ==>
;                                                   n * Prims.pow2 (k2 - k1) >= 0 /\
;                                                   (forall (return_val: Prims.nat).
;                                                       return_val == n * Prims.pow2 (k2 - k1) ==>
;                                                       n * Prims.pow2 (k2 - k1) == return_val ==>
;                                                       (Prims.pow2 k1 > 0 ==>
;                                                         Prims.pow2 k1 >= 0 /\ Prims.pow2 k1 > 0) /\
;                                                       (forall (return_val: k: Prims.nat{k > 0}).
;                                                           return_val == Prims.pow2 k1 ==>
;                                                           (forall (pure_result: Prims.unit).
;                                                               n * Prims.pow2 (k2 - k1) *
;                                                               Prims.pow2 k1 %
;                                                               Prims.pow2 k1 ==
;                                                               0 ==>
;                                                               p pure_result)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_past_mod’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_ad53f3413fd15db5258446e997071714 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(493,2-496,47); use=FStar.UInt128.fst(493,2-496,47)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(493,2-496,47)
           (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(492,25-492,32)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(493,2-496,47)
           (not (= (Prims.pow2 @x1) (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(493,2-496,47)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(492,8-492,38); use=FStar.UInt128.fst(493,2-496,47)
               (or
                label_3
                ;; def=FStar.UInt128.fst(492,8-492,38); use=FStar.UInt128.fst(493,2-496,47)
                (=
                 (Prims.op_Modulus (Prims.op_Star @x0 (Prims.pow2 @x2)) (Prims.pow2 @x1))
                 (BoxInt 0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(493,2-496,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(493,2-496,47)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(493,2-496,47)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(493,2-496,47)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(493,2-493,8)
          (and
           ;; def=FStar.UInt128.fst(493,9-493,31); use=FStar.UInt128.fst(493,2-493,8)
           (or
            label_4
            ;; def=FStar.UInt128.fst(493,9-493,31); use=FStar.UInt128.fst(493,2-493,8)
            (= @x2 (Prims.op_Addition (Prims.op_Subtraction @x2 @x1) @x1)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(493,2-493,8)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.unit)
               ;; def=FStar.UInt128.fst(493,9-493,31); use=FStar.UInt128.fst(493,2-493,8)
               (= @x2 (Prims.op_Addition (Prims.op_Subtraction @x2 @x1) @x1)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(493,2-496,47)
              (and
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(494,17-494,26)
               (or
                label_5
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(494,17-494,26)
                (>= (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.nat)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                   (= @x5 (Prims.op_Subtraction @x2 @x1)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(494,7-494,16)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(494,7-494,16)
                      (=
                       (Prims.op_Star (Prims.pow2 (Prims.op_Subtraction @x2 @x1)) (Prims.pow2 @x1))
                       (Prims.pow2 (Prims.op_Addition (Prims.op_Subtraction @x2 @x1) @x1))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(493,2-496,47)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(495,31-495,40)
                      (or
                       label_6
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(495,31-495,40)
                       (>= (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.nat)
                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                          (= @x7 (Prims.op_Subtraction @x2 @x1)))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(493,2-496,47)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.pos)
                             ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(495,25-495,41)
                             (= (Prims.pow2 (Prims.op_Subtraction @x2 @x1)) @x8))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.pos)
                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                                (= @x9 (Prims.pow2 (Prims.op_Subtraction @x2 @x1)))
                                ;; def=FStar.Math.Lemmas.fsti(65,30-65,31); use=FStar.UInt128.fst(493,2-496,47)
                                (= (Prims.pow2 (Prims.op_Subtraction @x2 @x1)) @x9))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(495,7-495,22)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.Math.Lemmas.fsti(66,2-66,27); use=FStar.UInt128.fst(495,7-495,22)
                                   (=
                                    (Prims.op_Star
                                     (Prims.op_Star @x0 (Prims.pow2 (Prims.op_Subtraction @x2 @x1)))
                                     (Prims.pow2 @x1))
                                    (Prims.op_Star
                                     @x0
                                     (Prims.op_Star
                                      (Prims.pow2 (Prims.op_Subtraction @x2 @x1))
                                      (Prims.pow2 @x1)))))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(493,2-496,47)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,27-496,36)
                                   (or
                                    label_7
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,27-496,36)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x1))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                                       (= @x11 (Prims.op_Subtraction @x2 @x1)))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(493,2-496,47)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 Prims.pos)
                                          ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(496,22-496,36)
                                          (= (Prims.pow2 (Prims.op_Subtraction @x2 @x1)) @x12))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                                         (forall ((@x13 Term))
                                          (! (implies
                                            (and
                                             (HasType @x13 Prims.pos)
                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                                             (= @x13 (Prims.pow2 (Prims.op_Subtraction @x2 @x1)))
                                             ;; def=FStar.UInt128.fst(493,2-496,47); use=FStar.UInt128.fst(493,2-496,47)
                                             (= (Prims.pow2 (Prims.op_Subtraction @x2 @x1)) @x13))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(493,2-496,47)
                                            (forall ((@x14 Term))
                                             (! (implies
                                               (and
                                                (HasType @x14 Prims.int)
                                                ;; def=FStar.UInt128.fst(485,22-496,37); use=FStar.UInt128.fst(496,2-496,37)
                                                (=
                                                 (Prims.op_Star
                                                  @x0
                                                  (Prims.pow2 (Prims.op_Subtraction @x2 @x1)))
                                                 @x14))
                                               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(493,2-496,47)
                                               (and
                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,17-496,37)
                                                (or
                                                 label_8
                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,17-496,37)
                                                 (>=
                                                  (BoxInt_proj_0
                                                   (Prims.op_Star
                                                    @x0
                                                    (Prims.pow2 (Prims.op_Subtraction @x2 @x1))))
                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                                                (forall ((@x15 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x15 Prims.nat)
                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                                                    (=
                                                     @x15
                                                     (Prims.op_Star
                                                      @x0
                                                      (Prims.pow2 (Prims.op_Subtraction @x2 @x1))))
                                                    ;; def=FStar.UInt128.fst(485,20-496,37); use=FStar.UInt128.fst(493,2-496,47)
                                                    (=
                                                     (Prims.op_Star
                                                      @x0
                                                      (Prims.pow2 (Prims.op_Subtraction @x2 @x1)))
                                                     @x15))
                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(493,2-496,47)
                                                   (and
                                                    (implies
                                                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(496,38-496,47)
                                                     (>
                                                      (BoxInt_proj_0 (Prims.pow2 @x1))
                                                      (BoxInt_proj_0 (BoxInt 0)))
                                                     ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(496,38-496,47)
                                                     (and
                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,38-496,47)
                                                      (or
                                                       label_9
                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(496,38-496,47)
                                                       (>=
                                                        (BoxInt_proj_0 (Prims.pow2 @x1))
                                                        (BoxInt_proj_0 (BoxInt 0))))
                                                      ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(496,38-496,47)
                                                      (or
                                                       label_10
                                                       ;; def=FStar.UInt128.fst(485,34-485,39); use=FStar.UInt128.fst(496,38-496,47)
                                                       (>
                                                        (BoxInt_proj_0 (Prims.pow2 @x1))
                                                        (BoxInt_proj_0 (BoxInt 0))))))
                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(493,2-496,47)
                                                    (forall ((@x16 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x16
                                                         Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(493,2-496,47)
                                                        (= @x16 (Prims.pow2 @x1)))
                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(496,2-496,16)
                                                       (forall ((@x17 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x17 Prims.unit)
                                                           ;; def=FStar.UInt128.fst(486,8-486,26); use=FStar.UInt128.fst(496,2-496,16)
                                                           (=
                                                            (Prims.op_Modulus
                                                             (Prims.op_Star
                                                              (Prims.op_Star
                                                               @x0
                                                               (Prims.pow2
                                                                (Prims.op_Subtraction @x2 @x1)))
                                                              (Prims.pow2 @x1))
                                                             (Prims.pow2 @x1))
                                                            (BoxInt 0)))
                                                          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(496,2-496,16)
                                                          (Valid
                                                           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(496,2-496,16)
                                                           (ApplyTT @x3 @x17)))
                                                         :qid @query.17)))
                                                      :qid @query.16))))
                                                  :qid @query.15))))
                                              :qid @query.14)))
                                           :qid @query.13)))
                                        :qid @query.12)))
                                     :qid @query.11))))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7))))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4))))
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

; QUERY ID: (FStar.UInt128.shift_past_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.UInt128.fst(498,25-498,35); use=FStar.UInt128.fst(498,25-498,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(498,31-498,34)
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



; Encoding query formula : forall (a: Prims.nat) (k: Prims.nat{k > 0}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k >= 0 /\ k > 0 ==> k <> 0) /\
;   (forall (any_result: k: Prims.nat{k > 0}).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           a % k == any_result ==>
;           (k >= 0 /\ k > 0 ==> k <> 0) /\
;           (forall (any_result: k: Prims.nat{k > 0}).
;               k == any_result ==>
;               (forall (any_result: Prims.int).
;                   a % k % k == any_result ==> k >= 0 /\ k > 0 ==> k <> 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.mod_double’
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
   ;; def=FStar.UInt128.fst(498,0-499,30); use=FStar.UInt128.fst(498,0-499,30)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(499,10-499,30)
      (and
       (implies
        ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(499,15-499,16)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(499,15-499,16)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(499,15-499,16)
         (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,15-499,16)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,15-499,16)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(499,10-499,30)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
           ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(499,10-499,30)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(499,10-499,30)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(499,10-499,30)
              (= (Prims.op_Modulus @x0 @x1) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(499,10-499,30)
             (and
              (implies
               ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(499,19-499,20)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(499,19-499,20)
                (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(499,19-499,20)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,19-499,20)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,19-499,20)
                (not (= @x1 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(499,10-499,30)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                  ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(499,10-499,30)
                  (= @x1 @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(499,10-499,30)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.int)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(499,10-499,30)
                     (= (Prims.op_Modulus (Prims.op_Modulus @x0 @x1) @x1) @x6)
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(499,28-499,29)
                     (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(499,28-499,29)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,28-499,29)
                    (or
                     label_3
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(499,28-499,29)
                     (not (= @x1 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.mod_double, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.UInt128.fst(498,25-498,35); use=FStar.UInt128.fst(500,4-500,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(500,4-500,14)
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
; Encoding query formula : forall (a: Prims.nat) (k: Prims.nat{k > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a % k % k == a % k ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit). a % k % (1 * k) == a % k ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_double’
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
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(501,2-501,15)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(501,2-501,15)
              (or
               label_2
               ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(501,2-501,15)
               (= (Prims.op_Modulus (Prims.op_Modulus @x0 @x1) @x1) (Prims.op_Modulus @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(501,2-501,15)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.UInt128.fst(203,10-203,37); use=FStar.UInt128.fst(501,2-501,9)
             (=
              (Prims.op_Modulus (Prims.op_Modulus @x0 @x1) (Prims.op_Star (BoxInt 1) @x1))
              (Prims.op_Modulus @x0 @x1)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(501,2-501,15)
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

; QUERY ID: (FStar.UInt128.mod_double, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n1: Prims.nat)
;   (n2: Prims.nat)
;   (a1: FStar.UInt.uint_t n1)
;   (a2: FStar.UInt.uint_t n2)
;   (s: Prims.nat).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) n1 + s >= 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (a1 + a2 * Prims.pow2 n1) * Prims.pow2 s == a1 * Prims.pow2 s + a2 * Prims.pow2 (n1 + s) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (a1 + a2 * Prims.pow2 n1) * Prims.pow2 s =
;           a1 * Prims.pow2 s + a2 * Prims.pow2 n1 * Prims.pow2 s ==>
;           (forall (pure_result: Prims.unit).
;               a2 * Prims.pow2 n1 * Prims.pow2 s = a2 * (Prims.pow2 n1 * Prims.pow2 s) ==>
;               (forall (pure_result: Prims.unit).
;                   Prims.pow2 n1 * Prims.pow2 s = Prims.pow2 (n1 + s) ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_left_large_val’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1))
       (HasType @x4 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(505,2-507,21); use=FStar.UInt128.fst(505,2-507,21)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(504,66-504,72)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(505,2-507,21)
           (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x4)) (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(505,2-507,21)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_2 (HasType @x6 Prims.unit))
               ;; def=FStar.UInt128.fst(504,8-504,74); use=FStar.UInt128.fst(505,2-507,21)
               (or
                label_3
                ;; def=FStar.UInt128.fst(504,8-504,74); use=FStar.UInt128.fst(505,2-507,21)
                (=
                 (Prims.op_Star
                  (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
                  (Prims.pow2 @x4))
                 (Prims.op_Addition
                  (Prims.op_Star @x2 (Prims.pow2 @x4))
                  (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(505,2-507,21)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(505,2-507,21)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(505,2-507,21)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(505,2-507,21)
                (ApplyTT @x5 @x6)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(505,7-505,30)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(53,2-53,31); use=FStar.UInt128.fst(505,7-505,30)
              (=
               (Prims.op_Star
                (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
                (Prims.pow2 @x4))
               (Prims.op_Addition
                (Prims.op_Star @x2 (Prims.pow2 @x4))
                (Prims.op_Star (Prims.op_Star @x3 (Prims.pow2 @x0)) (Prims.pow2 @x4)))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(506,7-506,22)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Prims.unit)
                 ;; def=FStar.Math.Lemmas.fsti(66,2-66,27); use=FStar.UInt128.fst(506,7-506,22)
                 (=
                  (Prims.op_Star (Prims.op_Star @x3 (Prims.pow2 @x0)) (Prims.pow2 @x4))
                  (Prims.op_Star @x3 (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x4)))))
                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(507,7-507,16)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Prims.unit)
                    ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(507,7-507,16)
                    (=
                     (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x4))
                     (Prims.pow2 (Prims.op_Addition @x0 @x4))))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(507,7-507,16)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(507,7-507,16)
                    (ApplyTT @x5 @x8)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.shift_left_large_val, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
(declare-fun Tm_refine_ad53f3413fd15db5258446e997071714 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(510,89-510,106); use=FStar.UInt128.fst(510,89-510,106)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ad53f3413fd15db5258446e997071714 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ad53f3413fd15db5258446e997071714 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad53f3413fd15db5258446e997071714))
  :named refinement_kinding_Tm_refine_ad53f3413fd15db5258446e997071714))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(510,89-510,106); use=FStar.UInt128.fst(510,89-510,106)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad53f3413fd15db5258446e997071714 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(510,97-510,104); use=FStar.UInt128.fst(510,97-510,104)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad53f3413fd15db5258446e997071714 @x2)))
    :qid refinement_interpretation_Tm_refine_ad53f3413fd15db5258446e997071714))
  :named refinement_interpretation_Tm_refine_ad53f3413fd15db5258446e997071714))
; haseq for Tm_refine_ad53f3413fd15db5258446e997071714
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(510,89-510,106); use=FStar.UInt128.fst(510,89-510,106)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad53f3413fd15db5258446e997071714 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ad53f3413fd15db5258446e997071714 @x0))))
    :qid haseqTm_refine_ad53f3413fd15db5258446e997071714))
  :named haseqTm_refine_ad53f3413fd15db5258446e997071714))

(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(229,33-229,45); use=FStar.UInt128.fst(514,2-514,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(514,2-514,9)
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
(declare-fun Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(515,2-515,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3))
  :named refinement_kinding_Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(515,2-515,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(491,44-491,52); use=FStar.UInt128.fst(515,2-515,16)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Addition @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3))
  :named refinement_interpretation_Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3))
; haseq for Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(491,36-491,54); use=FStar.UInt128.fst(515,2-515,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3 @x0 @x1))))
    :qid haseqTm_refine_1b16779c4a6c8563d2a4a1575edd67d3))
  :named haseqTm_refine_1b16779c4a6c8563d2a4a1575edd67d3))

; Encoding query formula : forall (n1: Prims.nat)
;   (n2: Prims.nat)
;   (a1: FStar.UInt.uint_t n1)
;   (a2: FStar.UInt.uint_t n2)
;   (s: Prims.nat{s >= n2}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       n1 + n2 >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == n1 + n2 ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 (n1 + n2) == any_result ==>
;               (Prims.pow2 (n1 + n2) > 0 ==> Prims.pow2 (n1 + n2) <> 0) /\
;               (forall (return_val: Prims.nonzero).
;                   return_val == Prims.pow2 (n1 + n2) ==>
;                   Prims.pow2 (n1 + n2) == return_val ==>
;                   (forall (any_result: Prims.int).
;                       (a1 + a2 * Prims.pow2 n1) * Prims.pow2 s % Prims.pow2 (n1 + n2) == any_result ==>
;                       n1 + n2 >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == n1 + n2 ==>
;                           (forall (any_result: Prims.pos).
;                               Prims.pow2 (n1 + n2) == any_result ==>
;                               Prims.pow2 (n1 + n2) > 0 ==> Prims.pow2 (n1 + n2) <> 0))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (a1 + a2 * Prims.pow2 n1) * Prims.pow2 s % Prims.pow2 (n1 + n2) ==
;           a1 * Prims.pow2 s % Prims.pow2 (n1 + n2) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (a1 + a2 * Prims.pow2 n1) * Prims.pow2 s == a1 * Prims.pow2 s + a2 * Prims.pow2 (n1 + s) ==>
;           a1 * Prims.pow2 s >= 0 /\
;           (forall (return_val: Prims.nat).
;               return_val == a1 * Prims.pow2 s ==>
;               n1 + s >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == n1 + s ==>
;                   (forall (any_result: Prims.pos).
;                       Prims.pow2 (n1 + s) == any_result ==>
;                       (forall (return_val: Prims.pos).
;                           return_val == Prims.pow2 (n1 + s) ==>
;                           Prims.pow2 (n1 + s) == return_val ==>
;                           (forall (any_result: Prims.int).
;                               a2 * Prims.pow2 (n1 + s) == any_result ==>
;                               a2 * Prims.pow2 (n1 + s) >= 0 /\
;                               (forall (return_val: Prims.nat).
;                                   return_val == a2 * Prims.pow2 (n1 + s) ==>
;                                   a2 * Prims.pow2 (n1 + s) == return_val ==>
;                                   n1 + n2 >= 0 /\
;                                   (forall (return_val: Prims.nat).
;                                       return_val == n1 + n2 ==>
;                                       (forall (any_result: Prims.pos).
;                                           Prims.pow2 (n1 + n2) == any_result ==>
;                                           (Prims.pow2 (n1 + n2) > 0 ==>
;                                             Prims.pow2 (n1 + n2) >= 0 /\ Prims.pow2 (n1 + n2) > 0) /\
;                                           (forall (return_val: k: Prims.nat{k > 0}).
;                                               return_val == Prims.pow2 (n1 + n2) ==>
;                                               Prims.pow2 (n1 + n2) == return_val ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   (a1 * Prims.pow2 s % Prims.pow2 (n1 + n2) +
;                                                     a2 * Prims.pow2 (n1 + s) % Prims.pow2 (n1 + n2)) %
;                                                   Prims.pow2 (n1 + n2) ==
;                                                   (a1 * Prims.pow2 s + a2 * Prims.pow2 (n1 + s)) %
;                                                   Prims.pow2 (n1 + n2) ==>
;                                                   (FStar.UInt.size a2 n2 ==> a2 >= 0) /\
;                                                   (forall (any_result: FStar.UInt.uint_t n2).
;                                                       a2 == any_result ==>
;                                                       n1 + n2 >= 0 /\
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val == n1 + n2 ==>
;                                                           n1 + s >= 0 /\ n1 + s >= n1 + n2 /\
;                                                           (forall (return_val:
;                                                               k2: Prims.nat{k2 >= n1 + n2}).
;                                                               return_val == n1 + s ==>
;                                                               (forall (pure_result: Prims.unit).
;                                                                   a2 * Prims.pow2 (n1 + s) %
;                                                                   Prims.pow2 (n1 + n2) ==
;                                                                   0 ==>
;                                                                   a1 * Prims.pow2 s >= 0 /\
;                                                                   (forall (return_val: Prims.nat).
;                                                                       return_val ==
;                                                                       a1 * Prims.pow2 s ==>
;                                                                       n1 + n2 >= 0 /\
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val == n1 + n2 ==>
;                                                                           (forall (any_result:
;                                                                               Prims.pos).
;                                                                               Prims.pow2 (n1 + n2) ==
;                                                                               any_result ==>
;                                                                               (Prims.pow2 (n1 + n2) >
;                                                                                 0 ==>
;                                                                                 Prims.pow2 (n1 + n2) >=
;                                                                                 0 /\
;                                                                                 Prims.pow2 (n1 + n2) >
;                                                                                 0) /\
;                                                                               (forall (return_val:
;                                                                                   k:
;                                                                                   Prims.nat{k > 0}).
;                                                                                   return_val ==
;                                                                                   Prims.pow2 (n1 +
;                                                                                       n2) ==>
;                                                                                   Prims.pow2 (n1 +
;                                                                                       n2) ==
;                                                                                   return_val ==>
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       a1 *
;                                                                                       Prims.pow2 s %
;                                                                                       Prims.pow2 (n1 +
;                                                                                           n2) %
;                                                                                       Prims.pow2 (n1 +
;                                                                                           n2) ==
;                                                                                       a1 *
;                                                                                       Prims.pow2 s %
;                                                                                       Prims.pow2 (n1 +
;                                                                                           n2) ==>
;                                                                                       (forall (any_result:
;                                                                                           Prims.unit)
;                                                                                         .
;                                                                                           p any_result
;                                                                                           ))))))))))
;                                               ))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_left_large_lemma’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x1))
       (HasType @x4 (Tm_refine_ad53f3413fd15db5258446e997071714 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(513,2-517,4); use=FStar.UInt128.fst(513,2-517,4)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(511,47-511,54)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(513,2-517,4)
            (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
               (= @x6 (Prims.op_Addition @x0 @x1)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 Prims.pos)
                  ;; def=Prims.fst(659,23-659,30); use=FStar.UInt128.fst(513,2-517,4)
                  (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) @x7))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(513,2-517,4)
                   (>
                    (BoxInt_proj_0 (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                    (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(511,42-511,54)
                   (or
                    label_2
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(513,2-517,4)
                    (not (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) (BoxInt 0)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Prims.nonzero)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                      (= @x8 (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                      ;; def=FStar.UInt128.fst(511,8-512,38); use=FStar.UInt128.fst(513,2-517,4)
                      (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) @x8))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 Prims.int)
                         ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(513,2-517,4)
                         (=
                          (Prims.op_Modulus
                           (Prims.op_Star
                            (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
                            (Prims.pow2 @x4))
                           (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                          @x9))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(512,30-512,37)
                         (or
                          label_3
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(513,2-517,4)
                          (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.nat)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                             (= @x10 (Prims.op_Addition @x0 @x1)))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 Prims.pos)
                                ;; def=Prims.fst(659,23-659,30); use=FStar.UInt128.fst(513,2-517,4)
                                (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) @x11)
                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(513,2-517,4)
                                (>
                                 (BoxInt_proj_0 (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(512,25-512,37)
                               (or
                                label_4
                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(513,2-517,4)
                                (not (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) (BoxInt 0)))))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(513,2-517,4)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_5 (HasType @x6 Prims.unit))
               ;; def=FStar.UInt128.fst(511,8-512,38); use=FStar.UInt128.fst(513,2-517,4)
               (or
                label_6
                ;; def=FStar.UInt128.fst(511,8-512,38); use=FStar.UInt128.fst(513,2-517,4)
                (=
                 (Prims.op_Modulus
                  (Prims.op_Star
                   (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
                   (Prims.pow2 @x4))
                  (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                 (Prims.op_Modulus
                  (Prims.op_Star @x2 (Prims.pow2 @x4))
                  (Prims.pow2 (Prims.op_Addition @x0 @x1))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(513,2-517,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(513,2-517,4)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(513,2-517,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(513,2-517,4)
                (ApplyTT @x5 @x6)))
             :qid @query.9)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(513,2-513,22)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.UInt128.fst(504,8-504,74); use=FStar.UInt128.fst(513,2-513,22)
              (=
               (Prims.op_Star
                (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 @x0)))
                (Prims.pow2 @x4))
               (Prims.op_Addition
                (Prims.op_Star @x2 (Prims.pow2 @x4))
                (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4))))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,10-514,23)
              (or
               label_7
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,10-514,23)
               (>= (BoxInt_proj_0 (Prims.op_Star @x2 (Prims.pow2 @x4))) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                  (= @x7 (Prims.op_Star @x2 (Prims.pow2 @x4))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,35-514,41)
                  (or
                   label_8
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,35-514,41)
                   (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x4)) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Prims.nat)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                      (= @x8 (Prims.op_Addition @x0 @x4)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 Prims.pos)
                         ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(514,30-514,41)
                         (= (Prims.pow2 (Prims.op_Addition @x0 @x4)) @x9))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.pos)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                            (= @x10 (Prims.pow2 (Prims.op_Addition @x0 @x4)))
                            ;; def=FStar.UInt128.fst(513,2-517,4); use=FStar.UInt128.fst(513,2-517,4)
                            (= (Prims.pow2 (Prims.op_Addition @x0 @x4)) @x10))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 Prims.int)
                               ;; def=FStar.UInt128.fst(229,26-514,42); use=FStar.UInt128.fst(514,2-514,42)
                               (= (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4))) @x11))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,24-514,42)
                               (or
                                label_9
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,24-514,42)
                                (>=
                                 (BoxInt_proj_0
                                  (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4))))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType @x12 Prims.nat)
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                   (=
                                    @x12
                                    (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4))))
                                   ;; def=FStar.UInt128.fst(229,23-514,42); use=FStar.UInt128.fst(513,2-517,4)
                                   (=
                                    (Prims.op_Star @x3 (Prims.pow2 (Prims.op_Addition @x0 @x4)))
                                    @x12))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,49-514,56)
                                   (or
                                    label_10
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,49-514,56)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 Prims.nat)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                       (= @x13 (Prims.op_Addition @x0 @x1)))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                      (forall ((@x14 Term))
                                       (! (implies
                                         (and
                                          (HasType @x14 Prims.pos)
                                          ;; def=FStar.UInt128.fst(229,33-514,57); use=FStar.UInt128.fst(514,2-514,57)
                                          (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) @x14))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                         (and
                                          (implies
                                           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(514,43-514,57)
                                           (>
                                            (BoxInt_proj_0 (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                            (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(514,43-514,57)
                                           (and
                                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,43-514,57)
                                            (or
                                             label_11
                                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(514,43-514,57)
                                             (>=
                                              (BoxInt_proj_0
                                               (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                              (BoxInt_proj_0 (BoxInt 0))))
                                            ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(514,43-514,57)
                                            (or
                                             label_12
                                             ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(514,43-514,57)
                                             (>
                                              (BoxInt_proj_0
                                               (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                              (BoxInt_proj_0 (BoxInt 0))))))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x15
                                               Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                              (= @x15 (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                              ;; def=FStar.UInt128.fst(229,33-514,57); use=FStar.UInt128.fst(513,2-517,4)
                                              (= (Prims.pow2 (Prims.op_Addition @x0 @x1)) @x15))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(514,2-514,9)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x16 Prims.unit)
                                                 ;; def=FStar.UInt128.fst(230,8-230,48); use=FStar.UInt128.fst(514,2-514,9)
                                                 (=
                                                  (Prims.op_Modulus
                                                   (Prims.op_Addition
                                                    (Prims.op_Modulus
                                                     (Prims.op_Star @x2 (Prims.pow2 @x4))
                                                     (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                                    (Prims.op_Modulus
                                                     (Prims.op_Star
                                                      @x3
                                                      (Prims.pow2 (Prims.op_Addition @x0 @x4)))
                                                     (Prims.pow2 (Prims.op_Addition @x0 @x1))))
                                                   (Prims.pow2 (Prims.op_Addition @x0 @x1)))
                                                  (Prims.op_Modulus
                                                   (Prims.op_Addition
                                                    (Prims.op_Star @x2 (Prims.pow2 @x4))
                                                    (Prims.op_Star
                                                     @x3
                                                     (Prims.pow2 (Prims.op_Addition @x0 @x4))))
                                                   (Prims.pow2 (Prims.op_Addition @x0 @x1)))))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                (and
                                                 (implies
                                                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(515,17-515,19)
                                                  (Valid
                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(515,17-515,19)
                                                   (FStar.UInt.size @x3 @x1))
                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,17-515,19)
                                                  (or
                                                   label_13
                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,17-515,19)
                                                   (>=
                                                    (BoxInt_proj_0 @x3)
                                                    (BoxInt_proj_0 (BoxInt 0)))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                                 (forall ((@x17 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x17 (FStar.UInt.uint_t @x1))
                                                     ;; def=FStar.UInt128.fst(491,20-510,72); use=FStar.UInt128.fst(513,2-517,4)
                                                     (= @x3 @x17))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                    (and
                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,20-515,27)
                                                     (or
                                                      label_14
                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,20-515,27)
                                                      (>=
                                                       (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))
                                                       (BoxInt_proj_0 (BoxInt 0))))
                                                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x18 Prims.nat)
                                                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                                         (= @x18 (Prims.op_Addition @x0 @x1)))
                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                        (and
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,28-515,34)
                                                         (or
                                                          label_15
                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(515,28-515,34)
                                                          (>=
                                                           (BoxInt_proj_0
                                                            (Prims.op_Addition @x0 @x4))
                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                         ;; def=FStar.UInt128.fst(491,44-491,52); use=FStar.UInt128.fst(515,28-515,34)
                                                         (or
                                                          label_16
                                                          ;; def=FStar.UInt128.fst(491,44-491,52); use=FStar.UInt128.fst(515,28-515,34)
                                                          (>=
                                                           (BoxInt_proj_0
                                                            (Prims.op_Addition @x0 @x4))
                                                           (BoxInt_proj_0
                                                            (Prims.op_Addition @x0 @x1))))
                                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                                         (forall ((@x19 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x19
                                                              (Tm_refine_1b16779c4a6c8563d2a4a1575edd67d3
                                                               @x0
                                                               @x1))
                                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                                             (= @x19 (Prims.op_Addition @x0 @x4)))
                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(515,2-515,16)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x20 Prims.unit)
                                                                ;; def=FStar.UInt128.fst(492,8-492,38); use=FStar.UInt128.fst(515,2-515,16)
                                                                (=
                                                                 (Prims.op_Modulus
                                                                  (Prims.op_Star
                                                                   @x3
                                                                   (Prims.pow2
                                                                    (Prims.op_Addition @x0 @x4)))
                                                                  (Prims.pow2
                                                                   (Prims.op_Addition @x0 @x1)))
                                                                 (BoxInt 0)))
                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                               (and
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,13-516,26)
                                                                (or
                                                                 label_17
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,13-516,26)
                                                                 (>=
                                                                  (BoxInt_proj_0
                                                                   (Prims.op_Star
                                                                    @x2
                                                                    (Prims.pow2 @x4)))
                                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                                                (forall ((@x21 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x21 Prims.nat)
                                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                                                    (=
                                                                     @x21
                                                                     (Prims.op_Star
                                                                      @x2
                                                                      (Prims.pow2 @x4))))
                                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                                   (and
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,33-516,40)
                                                                    (or
                                                                     label_18
                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,33-516,40)
                                                                     (>=
                                                                      (BoxInt_proj_0
                                                                       (Prims.op_Addition @x0 @x1))
                                                                      (BoxInt_proj_0 (BoxInt 0))))
                                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                                                    (forall ((@x22 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x22 Prims.nat)
                                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                                                        (=
                                                                         @x22
                                                                         (Prims.op_Addition @x0 @x1)))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                                                       (forall ((@x23 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x23 Prims.pos)
                                                                           ;; def=FStar.UInt128.fst(498,25-516,41); use=FStar.UInt128.fst(516,2-516,41)
                                                                           (=
                                                                            (Prims.pow2
                                                                             (Prims.op_Addition
                                                                              @x0
                                                                              @x1))
                                                                            @x23))
                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(513,2-517,4)
                                                                          (and
                                                                           (implies
                                                                            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(516,27-516,41)
                                                                            (>
                                                                             (BoxInt_proj_0
                                                                              (Prims.pow2
                                                                               (Prims.op_Addition
                                                                                @x0
                                                                                @x1)))
                                                                             (BoxInt_proj_0
                                                                              (BoxInt 0)))
                                                                            ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(516,27-516,41)
                                                                            (and
                                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,27-516,41)
                                                                             (or
                                                                              label_19
                                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(516,27-516,41)
                                                                              (>=
                                                                               (BoxInt_proj_0
                                                                                (Prims.pow2
                                                                                 (Prims.op_Addition
                                                                                  @x0
                                                                                  @x1)))
                                                                               (BoxInt_proj_0
                                                                                (BoxInt 0))))
                                                                             ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(516,27-516,41)
                                                                             (or
                                                                              label_20
                                                                              ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(516,27-516,41)
                                                                              (>
                                                                               (BoxInt_proj_0
                                                                                (Prims.pow2
                                                                                 (Prims.op_Addition
                                                                                  @x0
                                                                                  @x1)))
                                                                               (BoxInt_proj_0
                                                                                (BoxInt 0))))))
                                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(513,2-517,4)
                                                                           (forall ((@x24 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x24
                                                                                Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(513,2-517,4)
                                                                               (=
                                                                                @x24
                                                                                (Prims.pow2
                                                                                 (Prims.op_Addition
                                                                                  @x0
                                                                                  @x1)))
                                                                               ;; def=FStar.UInt128.fst(498,25-516,41); use=FStar.UInt128.fst(513,2-517,4)
                                                                               (=
                                                                                (Prims.pow2
                                                                                 (Prims.op_Addition
                                                                                  @x0
                                                                                  @x1))
                                                                                @x24))
                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(516,2-516,12)
                                                                              (forall ((@x25 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x25
                                                                                   Prims.unit)
                                                                                  ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(516,2-516,12)
                                                                                  (=
                                                                                   (Prims.op_Modulus
                                                                                    (Prims.op_Modulus
                                                                                     (Prims.op_Star
                                                                                      @x2
                                                                                      (Prims.pow2
                                                                                       @x4))
                                                                                     (Prims.pow2
                                                                                      (Prims.op_Addition
                                                                                       @x0
                                                                                       @x1)))
                                                                                    (Prims.pow2
                                                                                     (Prims.op_Addition
                                                                                      @x0
                                                                                      @x1)))
                                                                                   (Prims.op_Modulus
                                                                                    (Prims.op_Star
                                                                                     @x2
                                                                                     (Prims.pow2 @x4))
                                                                                    (Prims.pow2
                                                                                     (Prims.op_Addition
                                                                                      @x0
                                                                                      @x1)))))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                                                                 (forall
                                                                                   ((@x26 Term))
                                                                                  (! (implies
                                                                                    (HasType
                                                                                     @x26
                                                                                     Prims.unit)
                                                                                    ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                                                                    (Valid
                                                                                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(513,2-517,4)
                                                                                     (ApplyTT
                                                                                      @x5
                                                                                      @x26)))
                                                                                   :qid @query.30)))
                                                                                :qid @query.29)))
                                                                             :qid @query.28))))
                                                                         :qid @query.27)))
                                                                      :qid @query.26))))
                                                                  :qid @query.25))))
                                                              :qid @query.24)))
                                                           :qid @query.23))))
                                                       :qid @query.22))))
                                                   :qid @query.21))))
                                               :qid @query.20)))
                                            :qid @query.19))))
                                        :qid @query.18)))
                                     :qid @query.17))))
                                 :qid @query.16))))
                             :qid @query.15)))
                          :qid @query.14)))
                       :qid @query.13)))
                    :qid @query.12))))
                :qid @query.11))))
            :qid @query.10)))
         :qid @query.8))))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (FStar.UInt128.shift_left_large_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (s: Prims.nat) (_: Prims.squash (s >= 64)).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 128 > 0 ==> Prims.pow2 128 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 128 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt128.v a * Prims.pow2 s % Prims.pow2 128 == any_result ==>
;           Prims.pow2 128 > 0 ==> Prims.pow2 128 <> 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.shift_left_large_lemma_t’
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
   ;; def=FStar.UInt128.fst(520,0-523,53); use=FStar.UInt128.fst(520,0-523,53)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt128.t Dummy_value))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.squash (Prims.b2t (Prims.op_GreaterThanOrEqual @x1 (BoxInt 64))))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(522,17-523,52)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(522,35-522,43)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 128))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(522,35-522,43)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(522,35-522,43)
         (not (= (Prims.pow2 (BoxInt 128)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(522,17-523,52)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(522,17-523,52)
           (= @x3 (Prims.pow2 (BoxInt 128))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(522,17-523,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(522,17-523,52)
              (=
               (Prims.op_Modulus
                (Prims.op_Star (FStar.UInt128.v @x0) (Prims.pow2 @x1))
                (Prims.pow2 (BoxInt 128)))
               @x4)
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(523,43-523,51)
              (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 128))) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(523,43-523,51)
             (or
              label_2
              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(523,43-523,51)
              (not (= (Prims.pow2 (BoxInt 128)) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.shift_left_large_lemma_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.UInt128.t) (s: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     s >= 64 /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt128.v a * Prims.pow2 s % Prims.pow2 128 ==
;         FStar.UInt64.v a.low * Prims.pow2 s % Prims.pow2 128 ==>
;         p pure_result) ==>
;     s >= 64 /\
;     (forall (any_result: Prims.nat).
;         s == any_result ==>
;         (forall (pure_result: Prims.unit).
;             (FStar.UInt64.v a.low + FStar.UInt64.v a.high * Prims.pow2 64) * Prims.pow2 s %
;             Prims.pow2 128 ==
;             FStar.UInt64.v a.low * Prims.pow2 s % Prims.pow2 128 ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_left_large_lemma_t’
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
      (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt128.fst(521,18-521,27); use=FStar.UInt128.fst(525,2-525,63)
          (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 64)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(525,2-525,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(522,17-523,52); use=FStar.UInt128.fst(525,2-525,63)
              (or
               label_2
               ;; def=FStar.UInt128.fst(522,17-523,52); use=FStar.UInt128.fst(525,2-525,63)
               (=
                (Prims.op_Modulus
                 (Prims.op_Star (FStar.UInt128.v @x0) (Prims.pow2 @x1))
                 (Prims.pow2 (BoxInt 128)))
                (Prims.op_Modulus
                 (Prims.op_Star
                  (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                  (Prims.pow2 @x1))
                 (Prims.pow2 (BoxInt 128))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,63)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,63)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(525,2-525,63)
         (and
          ;; def=FStar.UInt128.fst(510,97-510,104); use=FStar.UInt128.fst(525,62-525,63)
          (or
           label_3
           ;; def=FStar.UInt128.fst(510,97-510,104); use=FStar.UInt128.fst(525,62-525,63)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(525,2-525,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=FStar.UInt128.fst(510,90-524,32); use=FStar.UInt128.fst(525,2-525,63)
              (= @x1 @x3))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(525,2-525,24)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.UInt128.fst(511,8-512,38); use=FStar.UInt128.fst(525,2-525,24)
                 (=
                  (Prims.op_Modulus
                   (Prims.op_Star
                    (Prims.op_Addition
                     (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                     (Prims.op_Star
                      (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
                      (Prims.pow2 (BoxInt 64))))
                    (Prims.pow2 @x1))
                   (Prims.pow2 (BoxInt 128)))
                  (Prims.op_Modulus
                   (Prims.op_Star
                    (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
                    (Prims.pow2 @x1))
                   (Prims.pow2 (BoxInt 128)))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,24)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(525,2-525,24)
                 (ApplyTT @x2 @x4)))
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

; QUERY ID: (FStar.UInt128.shift_left_large_lemma_t, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : FStar.UInt.size 64 32
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let u32_64’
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
   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(527,59-527,61)
   (or
    label_1
    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(527,59-527,61)
    (Valid
     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(527,59-527,61)
     (FStar.UInt.size (BoxInt 64) (BoxInt 32)))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (FStar.UInt128.u32_64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.nat) (n1: Prims.nat) (n2: Prims.nat{n2 <= n1}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   n1 - n2 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n1 - n2 ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 (n1 - n2) == any_result ==>
;           (Prims.pow2 (n1 - n2) > 0 ==> Prims.pow2 (n1 - n2) <> 0) /\
;           (forall (return_val: Prims.nonzero).
;               return_val == Prims.pow2 (n1 - n2) ==>
;               Prims.pow2 (n1 - n2) == return_val ==>
;               (forall (any_result: Prims.int).
;                   a / Prims.pow2 (n1 - n2) == any_result ==>
;                   Prims.pow2 n1 > 0 ==> Prims.pow2 n1 <> 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.div_pow2_diff’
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
   ;; def=FStar.UInt128.fst(529,0-531,57); use=FStar.UInt128.fst(529,0-531,57)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x1))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(531,11-531,56)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(531,21-531,30)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(531,21-531,30)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(531,11-531,56)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(531,11-531,56)
           (= @x4 (Prims.op_Subtraction @x1 @x2)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(531,11-531,56)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.pos)
              ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(531,14-531,30)
              (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(531,11-531,56)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(531,16-531,30)
               (>
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(531,16-531,30)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(531,16-531,30)
                (not (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(531,11-531,56)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.nonzero)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(531,11-531,56)
                  (= @x6 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                  ;; def=FStar.UInt128.fst(531,11-531,56); use=FStar.UInt128.fst(531,11-531,56)
                  (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(531,11-531,56)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.int)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(531,11-531,56)
                     (= (Prims.op_Division @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2))) @x7)
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(531,48-531,55)
                     (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(531,48-531,55)
                    (or
                     label_3
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(531,48-531,55)
                     (not (= (Prims.pow2 @x1) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.div_pow2_diff, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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

(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(211,27-211,39); use=FStar.UInt128.fst(535,2-535,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(535,2-535,13)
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


; Encoding query formula : forall (a: Prims.nat) (n1: Prims.nat) (n2: Prims.nat{n2 <= n1}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         a / Prims.pow2 (n1 - n2) == a * Prims.pow2 n2 / Prims.pow2 n1 ==> p pure_result) ==>
;     n1 - n2 >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == n1 - n2 ==>
;         (forall (pure_result: Prims.unit).
;             Prims.pow2 n2 * Prims.pow2 (n1 - n2) = Prims.pow2 (n2 + (n1 - n2)) ==>
;             (Prims.pow2 n1 > 0 ==> Prims.pow2 n1 <> 0) /\
;             (forall (return_val: Prims.nonzero).
;                 return_val == Prims.pow2 n1 ==>
;                 (forall (any_result: Prims.int).
;                     a * Prims.pow2 n2 / Prims.pow2 n1 == any_result ==>
;                     n1 - n2 >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == n1 - n2 ==>
;                         (forall (any_result: Prims.pos).
;                             Prims.pow2 (n1 - n2) == any_result ==>
;                             (forall (return_val: Prims.pos).
;                                 return_val == Prims.pow2 (n1 - n2) ==>
;                                 Prims.pow2 (n1 - n2) == return_val ==>
;                                 (forall (any_result: Prims.int).
;                                     Prims.pow2 n2 * Prims.pow2 (n1 - n2) == any_result ==>
;                                     Prims.pow2 n2 * Prims.pow2 (n1 - n2) <> 0 /\
;                                     (forall (return_val: Prims.nonzero).
;                                         return_val == Prims.pow2 n2 * Prims.pow2 (n1 - n2) ==>
;                                         Prims.pow2 n2 * Prims.pow2 (n1 - n2) == return_val ==>
;                                         (forall (any_result: Prims.int).
;                                             a * Prims.pow2 n2 /
;                                             (Prims.pow2 n2 * Prims.pow2 (n1 - n2)) ==
;                                             any_result ==>
;                                             (forall (any_result: Prims.prop).
;                                                 a * Prims.pow2 n2 / Prims.pow2 n1 ==
;                                                 a * Prims.pow2 n2 /
;                                                 (Prims.pow2 n2 * Prims.pow2 (n1 - n2)) ==
;                                                 any_result ==>
;                                                 a * Prims.pow2 n2 / Prims.pow2 n1 ==
;                                                 a * Prims.pow2 n2 /
;                                                 (Prims.pow2 n2 * Prims.pow2 (n1 - n2)) /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     a * Prims.pow2 n2 / Prims.pow2 n1 ==
;                                                     a * Prims.pow2 n2 /
;                                                     (Prims.pow2 n2 * Prims.pow2 (n1 - n2)) ==>
;                                                     a * Prims.pow2 n2 >= 0 /\
;                                                     (forall (return_val: Prims.nat).
;                                                         return_val == a * Prims.pow2 n2 ==>
;                                                         (Prims.pow2 n2 > 0 ==>
;                                                           Prims.pow2 n2 >= 0 /\ Prims.pow2 n2 > 0) /\
;                                                         (forall (return_val: m1: Prims.nat{m1 > 0}).
;                                                             return_val == Prims.pow2 n2 ==>
;                                                             n1 - n2 >= 0 /\
;                                                             (forall (return_val: Prims.nat).
;                                                                 return_val == n1 - n2 ==>
;                                                                 (forall (any_result: Prims.pos).
;                                                                     Prims.pow2 (n1 - n2) ==
;                                                                     any_result ==>
;                                                                     (Prims.pow2 (n1 - n2) > 0 ==>
;                                                                       Prims.pow2 (n1 - n2) >= 0 /\
;                                                                       Prims.pow2 (n1 - n2) > 0) /\
;                                                                     (forall (return_val:
;                                                                         m2: Prims.nat{m2 > 0}).
;                                                                         return_val ==
;                                                                         Prims.pow2 (n1 - n2) ==>
;                                                                         Prims.pow2 (n1 - n2) ==
;                                                                         return_val ==>
;                                                                         (forall (pure_result:
;                                                                             Prims.unit).
;                                                                             a * Prims.pow2 n2 /
;                                                                             (Prims.pow2 n2 *
;                                                                             Prims.pow2 (n1 - n2)) ==
;                                                                             a * Prims.pow2 n2 /
;                                                                             Prims.pow2 n2 /
;                                                                             Prims.pow2 (n1 - n2) ==>
;                                                                             (Prims.pow2 n2 > 0 ==>
;                                                                               Prims.pow2 n2 >= 0 /\
;                                                                               Prims.pow2 n2 > 0) /\
;                                                                             (forall (return_val:
;                                                                                 k: Prims.nat{k > 0})
;                                                                               .
;                                                                                 return_val ==
;                                                                                 Prims.pow2 n2 ==>
;                                                                                 (forall (pure_result:
;                                                                                     Prims.unit).
;                                                                                     a *
;                                                                                     Prims.pow2 n2 /
;                                                                                     Prims.pow2 n2 ==
;                                                                                     a ==>
;                                                                                     p pure_result)))
;                                                                     )))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_pow2_diff’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(533,2-536,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(531,11-531,56); use=FStar.UInt128.fst(533,2-536,28)
              (or
               label_2
               ;; def=FStar.UInt128.fst(531,11-531,56); use=FStar.UInt128.fst(533,2-536,28)
               (=
                (Prims.op_Division @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                (Prims.op_Division (Prims.op_Star @x0 (Prims.pow2 @x2)) (Prims.pow2 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(533,2-536,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(533,2-536,28)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(533,2-536,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(533,2-536,28)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(533,20-533,27)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(533,20-533,27)
           (>= (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
              (= @x4 (Prims.op_Subtraction @x1 @x2)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(533,7-533,16)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(533,7-533,16)
                 (=
                  (Prims.op_Star (Prims.pow2 @x2) (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                  (Prims.pow2 (Prims.op_Addition @x2 (Prims.op_Subtraction @x1 @x2)))))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(534,24-534,31)
                  (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(534,24-534,31)
                  (or
                   label_4
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(534,24-534,31)
                   (not (= (Prims.pow2 @x1) (BoxInt 0)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.nonzero)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                     (= @x6 (Prims.pow2 @x1)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.int)
                        ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(533,2-536,28)
                        (=
                         (Prims.op_Division (Prims.op_Star @x0 (Prims.pow2 @x2)) (Prims.pow2 @x1))
                         @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(534,65-534,74)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(534,65-534,74)
                         (>=
                          (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nat)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                            (= @x8 (Prims.op_Subtraction @x1 @x2)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.pos)
                               ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(534,60-534,74)
                               (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x9))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.pos)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                  (= @x10 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                  ;; def=FStar.UInt128.fst(533,2-536,28); use=FStar.UInt128.fst(533,2-536,28)
                                  (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x10))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.int)
                                     ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(534,47-534,75)
                                     (=
                                      (Prims.op_Star
                                       (Prims.pow2 @x2)
                                       (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                      @x11))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                    (and
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(534,49-534,75)
                                     (or
                                      label_6
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(534,49-534,75)
                                      (not
                                       (=
                                        (Prims.op_Star
                                         (Prims.pow2 @x2)
                                         (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                        (BoxInt 0))))
                                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.nonzero)
                                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                         (=
                                          @x12
                                          (Prims.op_Star
                                           (Prims.pow2 @x2)
                                           (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))
                                         ;; def=FStar.UInt128.fst(533,2-536,28); use=FStar.UInt128.fst(533,2-536,28)
                                         (=
                                          (Prims.op_Star
                                           (Prims.pow2 @x2)
                                           (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                          @x12))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Prims.int)
                                            ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(533,2-536,28)
                                            (=
                                             (Prims.op_Division
                                              (Prims.op_Star @x0 (Prims.pow2 @x2))
                                              (Prims.op_Star
                                               (Prims.pow2 @x2)
                                               (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))
                                             @x13))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.prop)
                                               ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(533,2-536,28)
                                               (=
                                                (Prims.eq2
                                                 U_zero
                                                 Prims.int
                                                 (Prims.op_Division
                                                  (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                  (Prims.pow2 @x1))
                                                 (Prims.op_Division
                                                  (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                  (Prims.op_Star
                                                   (Prims.pow2 @x2)
                                                   (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))))
                                                @x14))
                                              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(534,2-534,8)
                                              (and
                                               ;; def=FStar.UInt128.fst(534,9-534,76); use=FStar.UInt128.fst(534,2-534,8)
                                               (or
                                                label_7
                                                ;; def=FStar.UInt128.fst(534,9-534,76); use=FStar.UInt128.fst(534,2-534,8)
                                                (=
                                                 (Prims.op_Division
                                                  (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                  (Prims.pow2 @x1))
                                                 (Prims.op_Division
                                                  (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                  (Prims.op_Star
                                                   (Prims.pow2 @x2)
                                                   (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(534,2-534,8)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.unit)
                                                   ;; def=FStar.UInt128.fst(534,9-534,76); use=FStar.UInt128.fst(534,2-534,8)
                                                   (=
                                                    (Prims.op_Division
                                                     (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                     (Prims.pow2 @x1))
                                                    (Prims.op_Division
                                                     (Prims.op_Star @x0 (Prims.pow2 @x2))
                                                     (Prims.op_Star
                                                      (Prims.pow2 @x2)
                                                      (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))))
                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                                  (and
                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,14-535,27)
                                                   (or
                                                    label_8
                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,14-535,27)
                                                    (>=
                                                     (BoxInt_proj_0
                                                      (Prims.op_Star @x0 (Prims.pow2 @x2)))
                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x16 Prims.nat)
                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                                       (= @x16 (Prims.op_Star @x0 (Prims.pow2 @x2))))
                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                                      (and
                                                       (implies
                                                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(535,28-535,37)
                                                        (>
                                                         (BoxInt_proj_0 (Prims.pow2 @x2))
                                                         (BoxInt_proj_0 (BoxInt 0)))
                                                        ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(535,28-535,37)
                                                        (and
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,28-535,37)
                                                         (or
                                                          label_9
                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,28-535,37)
                                                          (>=
                                                           (BoxInt_proj_0 (Prims.pow2 @x2))
                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                         ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(535,28-535,37)
                                                         (or
                                                          label_10
                                                          ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(535,28-535,37)
                                                          (>
                                                           (BoxInt_proj_0 (Prims.pow2 @x2))
                                                           (BoxInt_proj_0 (BoxInt 0))))))
                                                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                                       (forall ((@x17 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x17
                                                            Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                                           (= @x17 (Prims.pow2 @x2)))
                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                                          (and
                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,44-535,51)
                                                           (or
                                                            label_11
                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,44-535,51)
                                                            (>=
                                                             (BoxInt_proj_0
                                                              (Prims.op_Subtraction @x1 @x2))
                                                             (BoxInt_proj_0 (BoxInt 0))))
                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                                           (forall ((@x18 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x18 Prims.nat)
                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                                               (=
                                                                @x18
                                                                (Prims.op_Subtraction @x1 @x2)))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(533,2-536,28)
                                                              (forall ((@x19 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x19 Prims.pos)
                                                                  ;; def=FStar.UInt128.fst(211,43-535,52); use=FStar.UInt128.fst(535,2-535,52)
                                                                  (=
                                                                   (Prims.pow2
                                                                    (Prims.op_Subtraction @x1 @x2))
                                                                   @x19))
                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                                                 (and
                                                                  (implies
                                                                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(535,38-535,52)
                                                                   (>
                                                                    (BoxInt_proj_0
                                                                     (Prims.pow2
                                                                      (Prims.op_Subtraction @x1 @x2)))
                                                                    (BoxInt_proj_0 (BoxInt 0)))
                                                                   ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(535,38-535,52)
                                                                   (and
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,38-535,52)
                                                                    (or
                                                                     label_12
                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(535,38-535,52)
                                                                     (>=
                                                                      (BoxInt_proj_0
                                                                       (Prims.pow2
                                                                        (Prims.op_Subtraction
                                                                         @x1
                                                                         @x2)))
                                                                      (BoxInt_proj_0 (BoxInt 0))))
                                                                    ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(535,38-535,52)
                                                                    (or
                                                                     label_13
                                                                     ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(535,38-535,52)
                                                                     (>
                                                                      (BoxInt_proj_0
                                                                       (Prims.pow2
                                                                        (Prims.op_Subtraction
                                                                         @x1
                                                                         @x2)))
                                                                      (BoxInt_proj_0 (BoxInt 0))))))
                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                                                  (forall ((@x20 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x20
                                                                       Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                                                      (=
                                                                       @x20
                                                                       (Prims.pow2
                                                                        (Prims.op_Subtraction
                                                                         @x1
                                                                         @x2)))
                                                                      ;; def=FStar.UInt128.fst(211,43-535,52); use=FStar.UInt128.fst(533,2-536,28)
                                                                      (=
                                                                       (Prims.pow2
                                                                        (Prims.op_Subtraction
                                                                         @x1
                                                                         @x2))
                                                                       @x20))
                                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(535,2-535,13)
                                                                     (forall ((@x21 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x21 Prims.unit)
                                                                         ;; def=FStar.UInt128.fst(212,8-212,38); use=FStar.UInt128.fst(535,2-535,13)
                                                                         (=
                                                                          (Prims.op_Division
                                                                           (Prims.op_Star
                                                                            @x0
                                                                            (Prims.pow2 @x2))
                                                                           (Prims.op_Star
                                                                            (Prims.pow2 @x2)
                                                                            (Prims.pow2
                                                                             (Prims.op_Subtraction
                                                                              @x1
                                                                              @x2))))
                                                                          (Prims.op_Division
                                                                           (Prims.op_Division
                                                                            (Prims.op_Star
                                                                             @x0
                                                                             (Prims.pow2 @x2))
                                                                            (Prims.pow2 @x2))
                                                                           (Prims.pow2
                                                                            (Prims.op_Subtraction
                                                                             @x1
                                                                             @x2)))))
                                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(533,2-536,28)
                                                                        (and
                                                                         (implies
                                                                          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(536,19-536,28)
                                                                          (>
                                                                           (BoxInt_proj_0
                                                                            (Prims.pow2 @x2))
                                                                           (BoxInt_proj_0 (BoxInt 0)))
                                                                          ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(536,19-536,28)
                                                                          (and
                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(536,19-536,28)
                                                                           (or
                                                                            label_14
                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(536,19-536,28)
                                                                            (>=
                                                                             (BoxInt_proj_0
                                                                              (Prims.pow2 @x2))
                                                                             (BoxInt_proj_0
                                                                              (BoxInt 0))))
                                                                           ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(536,19-536,28)
                                                                           (or
                                                                            label_15
                                                                            ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(536,19-536,28)
                                                                            (>
                                                                             (BoxInt_proj_0
                                                                              (Prims.pow2 @x2))
                                                                             (BoxInt_proj_0
                                                                              (BoxInt 0))))))
                                                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(533,2-536,28)
                                                                         (forall ((@x22 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x22
                                                                              Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(533,2-536,28)
                                                                             (=
                                                                              @x22
                                                                              (Prims.pow2 @x2)))
                                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(536,2-536,16)
                                                                            (forall ((@x23 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x23
                                                                                 Prims.unit)
                                                                                ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(536,2-536,16)
                                                                                (=
                                                                                 (Prims.op_Division
                                                                                  (Prims.op_Star
                                                                                   @x0
                                                                                   (Prims.pow2 @x2))
                                                                                  (Prims.pow2 @x2))
                                                                                 @x0))
                                                                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(536,2-536,16)
                                                                               (Valid
                                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(536,2-536,16)
                                                                                (ApplyTT @x3 @x23)))
                                                                              :qid @query.22)))
                                                                           :qid @query.21))))
                                                                       :qid @query.20)))
                                                                    :qid @query.19))))
                                                                :qid @query.18)))
                                                             :qid @query.17))))
                                                         :qid @query.16))))
                                                     :qid @query.15))))
                                                 :qid @query.14))))
                                             :qid @query.13)))
                                          :qid @query.12)))
                                       :qid @query.11))))
                                   :qid @query.10)))
                                :qid @query.9)))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5))))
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

; QUERY ID: (FStar.UInt128.div_pow2_diff, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat) (e1: Prims.nat) (e2: Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 e1 > 0 ==> Prims.pow2 e1 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 e1 ==>
;       (forall (any_result: Prims.int).
;           n % Prims.pow2 e1 == any_result ==>
;           (forall (any_result: Prims.int).
;               n % Prims.pow2 e1 * Prims.pow2 e2 == any_result ==> e1 + e2 >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.mod_mul_pow2’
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
   ;; def=FStar.UInt128.fst(538,0-539,57); use=FStar.UInt128.fst(538,0-539,57)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(539,8-539,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(539,13-539,20)
        (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(539,13-539,20)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(539,13-539,20)
         (not (= (Prims.pow2 @x1) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(539,8-539,57)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(539,8-539,57)
           (= @x4 (Prims.pow2 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(539,8-539,57)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(539,8-539,57)
              (= (Prims.op_Modulus @x0 (Prims.pow2 @x1)) @x5))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(539,8-539,57)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.int)
                 ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(539,8-539,57)
                 (= (Prims.op_Star (Prims.op_Modulus @x0 (Prims.pow2 @x1)) (Prims.pow2 @x2)) @x6))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(539,39-539,46)
                (or
                 label_2
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(539,39-539,46)
                 (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.mod_mul_pow2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (e1: Prims.nat) (e2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         n % Prims.pow2 e1 * Prims.pow2 e2 <= Prims.pow2 (e1 + e2) - Prims.pow2 e2 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         0 <= n % Prims.pow2 e1 /\ n % Prims.pow2 e1 < Prims.pow2 e1 /\
;         (n >= 0 ==> n % Prims.pow2 e1 <= n) ==>
;         (Prims.pow2 e2 > 0 ==> Prims.pow2 e2 >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == Prims.pow2 e2 ==>
;             (Prims.pow2 e1 > 0 ==> Prims.pow2 e1 <> 0) /\
;             (forall (return_val: Prims.nonzero).
;                 return_val == Prims.pow2 e1 ==>
;                 (forall (any_result: Prims.int).
;                     n % Prims.pow2 e1 == any_result ==>
;                     n % Prims.pow2 e1 <= Prims.pow2 e1 - 1 /\
;                     (forall (pure_result: Prims.unit).
;                         n % Prims.pow2 e1 * Prims.pow2 e2 <= (Prims.pow2 e1 - 1) * Prims.pow2 e2 ==>
;                         (Prims.pow2 e1 > 0 ==> Prims.pow2 e1 <> 0) /\
;                         (forall (return_val: Prims.nonzero).
;                             return_val == Prims.pow2 e1 ==>
;                             (forall (any_result: Prims.int).
;                                 n % Prims.pow2 e1 == any_result ==>
;                                 (forall (any_result: Prims.int).
;                                     n % Prims.pow2 e1 * Prims.pow2 e2 == any_result ==>
;                                     (forall (any_result: Prims.bool).
;                                         n % Prims.pow2 e1 * Prims.pow2 e2 <=
;                                         Prims.pow2 e1 * Prims.pow2 e2 - Prims.pow2 e2 ==
;                                         any_result ==>
;                                         (forall (any_result: Prims.prop).
;                                             n % Prims.pow2 e1 * Prims.pow2 e2 <=
;                                             Prims.pow2 e1 * Prims.pow2 e2 - Prims.pow2 e2 ==
;                                             any_result ==>
;                                             n % Prims.pow2 e1 * Prims.pow2 e2 <=
;                                             Prims.pow2 e1 * Prims.pow2 e2 - Prims.pow2 e2 /\
;                                             (forall (pure_result: Prims.unit).
;                                                 n % Prims.pow2 e1 * Prims.pow2 e2 <=
;                                                 Prims.pow2 e1 * Prims.pow2 e2 - Prims.pow2 e2 ==>
;                                                 (forall (pure_result: Prims.unit).
;                                                     Prims.pow2 e1 * Prims.pow2 e2 =
;                                                     Prims.pow2 (e1 + e2) ==>
;                                                     p pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_mul_pow2’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(541,2-544,22)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(541,2-544,22)
              (or
               label_2
               ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(541,2-544,22)
               (<=
                (BoxInt_proj_0
                 (Prims.op_Star (Prims.op_Modulus @x0 (Prims.pow2 @x1)) (Prims.pow2 @x2)))
                (BoxInt_proj_0
                 (Prims.op_Subtraction (Prims.pow2 (Prims.op_Addition @x1 @x2)) (Prims.pow2 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(541,2-544,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(541,2-544,22)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(541,2-544,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(541,2-544,22)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(541,7-541,19)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Math.Lemmas.fsti(171,43-171,53); use=FStar.UInt128.fst(541,7-541,19)
             (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Modulus @x0 (Prims.pow2 @x1))))
             ;; def=FStar.Math.Lemmas.fsti(171,57-171,66); use=FStar.UInt128.fst(541,7-541,19)
             (<
              (BoxInt_proj_0 (Prims.op_Modulus @x0 (Prims.pow2 @x1)))
              (BoxInt_proj_0 (Prims.pow2 @x1)))
             ;; def=FStar.Math.Lemmas.fsti(171,70-171,93); use=FStar.UInt128.fst(541,7-541,19)
             (implies
              ;; def=FStar.Math.Lemmas.fsti(171,71-171,77); use=FStar.UInt128.fst(541,7-541,19)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Math.Lemmas.fsti(171,82-171,92); use=FStar.UInt128.fst(541,7-541,19)
              (<= (BoxInt_proj_0 (Prims.op_Modulus @x0 (Prims.pow2 @x1))) (BoxInt_proj_0 @x0))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(541,2-544,22)
            (and
             (implies
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(542,27-542,36)
              (> (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(542,27-542,36)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(542,27-542,36)
               (>= (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(541,2-544,22)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(541,2-544,22)
                 (= @x5 (Prims.pow2 @x2)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(541,2-544,22)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(542,42-542,49)
                  (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(542,42-542,49)
                  (or
                   label_4
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(542,42-542,49)
                   (not (= (Prims.pow2 @x1) (BoxInt 0)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(541,2-544,22)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.nonzero)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(541,2-544,22)
                     (= @x6 (Prims.pow2 @x1)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(541,2-544,22)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.int)
                        ;; def=FStar.Math.Lemmas.fsti(31,34-31,35); use=FStar.UInt128.fst(541,2-544,22)
                        (= (Prims.op_Modulus @x0 (Prims.pow2 @x1)) @x7))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(542,7-542,26)
                       (and
                        ;; def=FStar.Math.Lemmas.fsti(32,12-32,20); use=FStar.UInt128.fst(542,7-542,26)
                        (or
                         label_5
                         ;; def=FStar.Math.Lemmas.fsti(32,12-32,20); use=FStar.UInt128.fst(542,7-542,26)
                         (<=
                          (BoxInt_proj_0 (Prims.op_Modulus @x0 (Prims.pow2 @x1)))
                          (BoxInt_proj_0 (Prims.op_Subtraction (Prims.pow2 @x1) (BoxInt 1)))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(542,7-542,26)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.unit)
                            ;; def=FStar.Math.Lemmas.fsti(33,12-33,28); use=FStar.UInt128.fst(542,7-542,26)
                            (<=
                             (BoxInt_proj_0
                              (Prims.op_Star
                               (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                               (Prims.pow2 @x2)))
                             (BoxInt_proj_0
                              (Prims.op_Star
                               (Prims.op_Subtraction (Prims.pow2 @x1) (BoxInt 1))
                               (Prims.pow2 @x2)))))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(541,2-544,22)
                           (and
                            (implies
                             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(543,14-543,21)
                             (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0)))
                             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(543,14-543,21)
                             (or
                              label_6
                              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(543,14-543,21)
                              (not (= (Prims.pow2 @x1) (BoxInt 0)))))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(541,2-544,22)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.nonzero)
                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(541,2-544,22)
                                (= @x9 (Prims.pow2 @x1)))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(541,2-544,22)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.int)
                                   ;; def=FStar.UInt128.fst(541,2-544,22); use=FStar.UInt128.fst(541,2-544,22)
                                   (= (Prims.op_Modulus @x0 (Prims.pow2 @x1)) @x10))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(541,2-544,22)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.int)
                                      ;; def=FStar.UInt128.fst(541,2-544,22); use=FStar.UInt128.fst(541,2-544,22)
                                      (=
                                       (Prims.op_Star
                                        (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                                        (Prims.pow2 @x2))
                                       @x11))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(541,2-544,22)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.bool)
                                         ;; def=Prims.fst(165,9-165,10); use=FStar.UInt128.fst(541,2-544,22)
                                         (=
                                          (Prims.op_LessThanOrEqual
                                           (Prims.op_Star
                                            (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                                            (Prims.pow2 @x2))
                                           (Prims.op_Subtraction
                                            (Prims.op_Star (Prims.pow2 @x1) (Prims.pow2 @x2))
                                            (Prims.pow2 @x2)))
                                          @x12))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(541,2-544,22)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Prims.prop)
                                            ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(541,2-544,22)
                                            (=
                                             (Prims.b2t
                                              (Prims.op_LessThanOrEqual
                                               (Prims.op_Star
                                                (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                                                (Prims.pow2 @x2))
                                               (Prims.op_Subtraction
                                                (Prims.op_Star (Prims.pow2 @x1) (Prims.pow2 @x2))
                                                (Prims.pow2 @x2))))
                                             @x13))
                                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(543,2-543,8)
                                           (and
                                            ;; def=FStar.UInt128.fst(543,9-543,63); use=FStar.UInt128.fst(543,2-543,8)
                                            (or
                                             label_7
                                             ;; def=FStar.UInt128.fst(543,9-543,63); use=FStar.UInt128.fst(543,2-543,8)
                                             (<=
                                              (BoxInt_proj_0
                                               (Prims.op_Star
                                                (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                                                (Prims.pow2 @x2)))
                                              (BoxInt_proj_0
                                               (Prims.op_Subtraction
                                                (Prims.op_Star (Prims.pow2 @x1) (Prims.pow2 @x2))
                                                (Prims.pow2 @x2)))))
                                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(543,2-543,8)
                                            (forall ((@x14 Term))
                                             (! (implies
                                               (and
                                                (HasType @x14 Prims.unit)
                                                ;; def=FStar.UInt128.fst(543,9-543,63); use=FStar.UInt128.fst(543,2-543,8)
                                                (<=
                                                 (BoxInt_proj_0
                                                  (Prims.op_Star
                                                   (Prims.op_Modulus @x0 (Prims.pow2 @x1))
                                                   (Prims.pow2 @x2)))
                                                 (BoxInt_proj_0
                                                  (Prims.op_Subtraction
                                                   (Prims.op_Star (Prims.pow2 @x1) (Prims.pow2 @x2))
                                                   (Prims.pow2 @x2)))))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(544,7-544,16)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.unit)
                                                   ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(544,7-544,16)
                                                   (=
                                                    (Prims.op_Star (Prims.pow2 @x1) (Prims.pow2 @x2))
                                                    (Prims.pow2 (Prims.op_Addition @x1 @x2))))
                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(544,7-544,16)
                                                  (Valid
                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(544,7-544,16)
                                                   (ApplyTT @x3 @x15)))
                                                 :qid @query.14)))
                                              :qid @query.13))))
                                          :qid @query.12)))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9)))
                              :qid @query.8))))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5))))
               :qid @query.4))))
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

; QUERY ID: (FStar.UInt128.mod_mul_pow2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Prims.nat) (n: FStar.UInt.uint_t b) (s: Prims.nat{s <= b}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (Prims.pow2 s > 0 ==> Prims.pow2 s <> 0) /\
;       (forall (return_val: Prims.nonzero).
;           return_val == Prims.pow2 s ==>
;           (forall (any_result: Prims.int). n / Prims.pow2 s == any_result ==> b - s >= 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). n / Prims.pow2 s < Prims.pow2 (b - s) ==> p pure_result) ==>
;       s <= b /\ n < Prims.pow2 b /\
;       (forall (pure_result: Prims.unit). n / Prims.pow2 s < Prims.pow2 (b - s) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_div_bound’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(548,2-548,25); use=FStar.UInt128.fst(548,2-548,25)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(548,2-548,25)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(548,2-548,25)
            (> (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(547,13-547,19)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(548,2-548,25)
             (not (= (Prims.pow2 @x2) (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(548,2-548,25)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nonzero)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(548,2-548,25)
               (= @x4 (Prims.pow2 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(548,2-548,25)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(548,2-548,25)
                  (= (Prims.op_Division @x1 (Prims.pow2 @x2)) @x5))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(547,27-547,34)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(548,2-548,25)
                  (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(548,2-548,25)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(548,2-548,25)
               (or
                label_4
                ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(548,2-548,25)
                (<
                 (BoxInt_proj_0 (Prims.op_Division @x1 (Prims.pow2 @x2)))
                 (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
                (ApplyTT @x3 @x4)))
             :qid @query.5)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(548,2-548,25)
          (and
           ;; def=FStar.Math.Lemmas.fsti(178,12-178,18); use=FStar.UInt128.fst(548,7-548,19)
           (or
            label_5
            ;; def=FStar.Math.Lemmas.fsti(178,12-178,18); use=FStar.UInt128.fst(548,7-548,19)
            (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x0)))
           ;; def=FStar.Math.Lemmas.fsti(178,22-178,32); use=FStar.UInt128.fst(548,7-548,19)
           (or
            label_6
            ;; def=FStar.Math.Lemmas.fsti(178,22-178,32); use=FStar.UInt128.fst(548,7-548,19)
            (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 @x0))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(548,2-548,25)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.unit)
               ;; def=FStar.Math.Lemmas.fsti(179,11-179,34); use=FStar.UInt128.fst(548,7-548,19)
               (<
                (BoxInt_proj_0 (Prims.op_Division @x1 (Prims.pow2 @x2)))
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 @x2)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(548,2-548,25)
               (ApplyTT @x3 @x4)))
             :qid @query.6))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.pow2_div_bound, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.shift_left_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.UInt.shift_left (Term Term Term) Term)
(declare-fun FStar.UInt.shift_right (Term Term Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun FStar.UInt128.u32_64 (Dummy_sort) Term)
(declare-fun FStar.UInt32.sub (Term Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.UInt64.add (Term Term) Term)
(declare-fun FStar.UInt64.shift_left (Term Term) Term)
(declare-fun FStar.UInt64.shift_right (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 (Term Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_6ccf0869e6825997ab860bb25791c11f (Term Term) Term)
(declare-fun Tm_refine_aa4b3d268075d84252df525db1f85524 (Term Term) Term)
(declare-fun Tm_refine_bc552b2c624e2add758b3ac761c0c563 (Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
(declare-fun Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66 () Term)
(declare-fun Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 (Term Term) Term)
(declare-fun Tm_refine_ebf0af240d826e12ec6c1570ad81631c (Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; Equation for FStar.BitVector.shift_left_vec
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_left_vec @x0 @x1 @x2)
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
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 @x2 @x0)
          (FStar.BitVector.zero_vec @x2)))))))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_left_vec))
  :named equation_FStar.BitVector.shift_left_vec))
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
; Equation for FStar.UInt.shift_left
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_left @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_left_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_left))
  :named equation_FStar.UInt.shift_left))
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
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for FStar.UInt128.u32_64
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
     (FStar.UInt128.u32_64 @u0)
     (FStar.UInt32.uint_to_t (BoxInt 64)))
    :pattern
     (;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
      (FStar.UInt128.u32_64 @u0))
    :qid equation_FStar.UInt128.u32_64))
  :named equation_FStar.UInt128.u32_64))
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
; haseq for Tm_refine_6ccf0869e6825997ab860bb25791c11f
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1))))
    :qid haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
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
; haseq for Tm_refine_bc552b2c624e2add758b3ac761c0c563
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1))))
    :qid haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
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
; haseq for Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; haseq for Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1))))
    :qid haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; haseq for Tm_refine_ebf0af240d826e12ec6c1570ad81631c
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1))))
    :qid haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
; Lemma: FStar.BitVector.shift_left_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x2)))
     ;; def=FStar.BitVector.fsti(137,21-137,60); use=FStar.BitVector.fsti(137,21-137,60)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_1))
; Lemma: FStar.BitVector.shift_left_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(142,21-142,70); use=FStar.BitVector.fsti(142,21-142,70)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Addition @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_2))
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
; Lemma: FStar.UInt.shift_left_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_left_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(553,17-553,58); use=FStar.UInt.fsti(553,17-553,58)
     (=
      (FStar.UInt.shift_left @x0 @x1 @x2)
      (Prims.op_Modulus
       (Prims.op_Star @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))
       (Prims.pow2.fuel_instrumented ZFuel @x0))))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_left_value_lemma))
  :named lemma_FStar.UInt.shift_left_value_lemma))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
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
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,20-527,42); use=FStar.UInt128.fst(527,20-527,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt128.fst(527,28-527,41); use=FStar.UInt128.fst(527,28-527,41)
      (= (FStar.UInt32.v @x1) (BoxInt 64))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
    :qid refinement_interpretation_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
  :named refinement_interpretation_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(214,21-214,67); use=FStar.UInt64.fsti(214,21-214,67)
      (=
       (FStar.UInt.shift_left (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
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
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_left_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_left_vec))
  :named typing_FStar.BitVector.shift_left_vec))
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
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_left @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_left))
  :named typing_FStar.UInt.shift_left))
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
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.u32_64 @u0) Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66)
    :pattern ((FStar.UInt128.u32_64 @u0))
    :qid typing_FStar.UInt128.u32_64))
  :named typing_FStar.UInt128.u32_64))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,4-87,7); use=FStar.UInt64.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add @x0 @x1) (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
    :pattern ((FStar.UInt64.add @x0 @x1))
    :qid typing_FStar.UInt64.add))
  :named typing_FStar.UInt64.add))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,4-212,14); use=FStar.UInt64.fsti(212,4-212,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt64.fsti(213,12-213,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt64.shift_left @x0 @x1) (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
    :pattern ((FStar.UInt64.shift_left @x0 @x1))
    :qid typing_FStar.UInt64.shift_left))
  :named typing_FStar.UInt64.shift_left))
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
(declare-fun Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(551,38-551,62); use=FStar.UInt128.fst(551,38-551,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt128.fst(551,48-551,60); use=FStar.UInt128.fst(551,48-551,60)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
    :qid refinement_interpretation_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
  :named refinement_interpretation_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
; haseq for Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
(declare-fun Tm_refine_736a36f126e55a156e87d8a169910ef0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(553,105-566,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_736a36f126e55a156e87d8a169910ef0))
  :named refinement_kinding_Tm_refine_736a36f126e55a156e87d8a169910ef0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(553,105-566,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(552,12-552,26); use=FStar.UInt128.fst(553,105-566,18)
      (not (= (FStar.UInt32.v @x2) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2)))
    :qid refinement_interpretation_Tm_refine_736a36f126e55a156e87d8a169910ef0))
  :named refinement_interpretation_Tm_refine_736a36f126e55a156e87d8a169910ef0))
; haseq for Tm_refine_736a36f126e55a156e87d8a169910ef0
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(553,105-566,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0))))
    :qid haseqTm_refine_736a36f126e55a156e87d8a169910ef0))
  :named haseqTm_refine_736a36f126e55a156e87d8a169910ef0))
(declare-fun Tm_refine_8634b8cea33f1f5cba1ac603ce991931 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_8634b8cea33f1f5cba1ac603ce991931 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_8634b8cea33f1f5cba1ac603ce991931))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(546,40-546,55); use=FStar.UInt128.fst(563,2-563,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_8634b8cea33f1f5cba1ac603ce991931)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(563,2-563,16)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 64)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_8634b8cea33f1f5cba1ac603ce991931))
    :qid refinement_interpretation_Tm_refine_8634b8cea33f1f5cba1ac603ce991931))
  :named refinement_interpretation_Tm_refine_8634b8cea33f1f5cba1ac603ce991931))
; haseq for Tm_refine_8634b8cea33f1f5cba1ac603ce991931
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_8634b8cea33f1f5cba1ac603ce991931))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_8634b8cea33f1f5cba1ac603ce991931))
; Encoding query formula : forall (hi: FStar.UInt64.t) (lo: FStar.UInt64.t) (s: FStar.UInt32.t{FStar.UInt32.v s < 64}).
;   (forall (r: _: FStar.UInt64.t{FStar.UInt32.v s <> 0}).
;       (* - Could not prove post-condition *)
;       (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;       (forall (return_val: Prims.nat).
;           return_val == FStar.UInt32.v s ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 (FStar.UInt32.v s) == any_result ==>
;               (forall (return_val: Prims.pos).
;                   return_val == Prims.pow2 (FStar.UInt32.v s) ==>
;                   Prims.pow2 (FStar.UInt32.v s) == return_val ==>
;                   (forall (any_result: Prims.int).
;                       FStar.UInt64.v hi * Prims.pow2 (FStar.UInt32.v s) == any_result ==>
;                       (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;                       (forall (return_val: Prims.nonzero).
;                           return_val == Prims.pow2 64 ==>
;                           (forall (any_result: Prims.int).
;                               FStar.UInt64.v hi * Prims.pow2 (FStar.UInt32.v s) % Prims.pow2 64 ==
;                               any_result ==>
;                               64 - FStar.UInt32.v s >= 0 /\
;                               (forall (return_val: Prims.nat).
;                                   return_val == 64 - FStar.UInt32.v s ==>
;                                   (forall (any_result: Prims.pos).
;                                       Prims.pow2 (64 - FStar.UInt32.v s) == any_result ==>
;                                       Prims.pow2 (64 - FStar.UInt32.v s) > 0 ==>
;                                       Prims.pow2 (64 - FStar.UInt32.v s) <> 0))))))))) /\
;   (forall (p: Prims.pure_post FStar.UInt64.t).
;       FStar.UInt32.v s <> 0 /\
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt64.v pure_result =
;           FStar.UInt64.v hi * Prims.pow2 (FStar.UInt32.v s) % Prims.pow2 64 +
;           FStar.UInt64.v lo / Prims.pow2 (64 - FStar.UInt32.v s) ==>
;           p pure_result) ==>
;       FStar.UInt32.v s < 64 /\
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.shift_left (FStar.UInt64.v hi) (FStar.UInt32.v s) = FStar.UInt64.v pure_result ==>
;           FStar.UInt64.shift_left hi s == pure_result ==>
;           FStar.UInt.size (FStar.UInt32.v FStar.UInt128.u32_64 - FStar.UInt32.v s) 32 /\
;           (forall (pure_result: FStar.UInt32.t).
;               FStar.UInt32.v FStar.UInt128.u32_64 - FStar.UInt32.v s = FStar.UInt32.v pure_result ==>
;               FStar.UInt32.sub FStar.UInt128.u32_64 s == pure_result ==>
;               FStar.UInt32.v (FStar.UInt32.sub FStar.UInt128.u32_64 s) < 64 /\
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt.shift_right (FStar.UInt64.v lo)
;                     (FStar.UInt32.v (FStar.UInt32.sub FStar.UInt128.u32_64 s)) =
;                   FStar.UInt64.v pure_result ==>
;                   FStar.UInt64.shift_right lo (FStar.UInt32.sub FStar.UInt128.u32_64 s) ==
;                   pure_result ==>
;                   (forall (b: FStar.UInt.uint_t 32).
;                       FStar.UInt32.v s == b ==>
;                       64 - b >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == 64 - b ==>
;                           (forall (any_result: Prims.pos).
;                               Prims.pow2 (64 - b) == any_result ==>
;                               (Prims.pow2 (64 - b) > 0 ==> Prims.pow2 (64 - b) <> 0) /\
;                               (forall (return_val: Prims.nonzero).
;                                   return_val == Prims.pow2 (64 - b) ==>
;                                   Prims.pow2 (64 - b) == return_val ==>
;                                   (forall (any_result: Prims.int).
;                                       FStar.UInt64.v hi % Prims.pow2 (64 - b) == any_result ==>
;                                       (FStar.UInt.size b 32 ==> b >= 0) /\
;                                       (forall (any_result: FStar.UInt.uint_t 32).
;                                           b == any_result ==>
;                                           (forall (any_result: Prims.pos).
;                                               Prims.pow2 b == any_result ==>
;                                               (forall (return_val: Prims.pos).
;                                                   return_val == Prims.pow2 b ==>
;                                                   Prims.pow2 b == return_val ==>
;                                                   (forall (any_result: Prims.int).
;                                                       FStar.UInt64.v hi % Prims.pow2 (64 - b) *
;                                                       Prims.pow2 b ==
;                                                       any_result ==>
;                                                       64 - b >= 0 /\
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val == 64 - b ==>
;                                                           (forall (any_result: Prims.pos).
;                                                               Prims.pow2 (64 - b) == any_result ==>
;                                                               (Prims.pow2 (64 - b) > 0 ==>
;                                                                 Prims.pow2 (64 - b) <> 0) /\
;                                                               (forall (return_val: Prims.nonzero).
;                                                                   return_val == Prims.pow2 (64 - b) ==>
;                                                                   Prims.pow2 (64 - b) == return_val ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       FStar.UInt64.v lo /
;                                                                       Prims.pow2 (64 - b) ==
;                                                                       any_result ==>
;                                                                       64 - b >= 0 /\
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val == 64 - b ==>
;                                                                           (FStar.UInt.size b 32 ==>
;                                                                             b >= 0) /\
;                                                                           (forall (any_result:
;                                                                               FStar.UInt.uint_t 32).
;                                                                               b == any_result ==>
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   Prims.pow2 (64 - b
;                                                                                     ) *
;                                                                                   Prims.pow2 b =
;                                                                                   Prims.pow2 (64 - b +
;                                                                                       b) ==>
;                                                                                   (FStar.UInt.size (FStar.UInt64.v
;                                                                                           hi)
;                                                                                       64 ==>
;                                                                                     FStar.UInt64.v hi
;                                                                                      >=
;                                                                                     0) /\
;                                                                                   (forall (return_val:
;                                                                                       Prims.nat).
;                                                                                       return_val ==
;                                                                                       FStar.UInt64.v
;                                                                                         hi ==>
;                                                                                       (FStar.UInt.size
;                                                                                           b
;                                                                                           32 ==>
;                                                                                         b >= 0) /\
;                                                                                       (forall (any_result:
;                                                                                           FStar.UInt.uint_t
;                                                                                             32).
;                                                                                           b ==
;                                                                                           any_result ==>
;                                                                                           (forall (any_result:
;                                                                                               Prims.pos)
;                                                                                             .
;                                                                                               Prims.pow2
;                                                                                                 b ==
;                                                                                               any_result ==>
;                                                                                               64 - b >=
;                                                                                               0 /\
;                                                                                               (forall
;                                                                                                   (return_val:
;                                                                                                   Prims.nat)
;                                                                                                 .
;                                                                                                   return_val ==
;                                                                                                   64 -
;                                                                                                   b ==>
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       Prims.pos)
;                                                                                                     .
;                                                                                                       Prims.pow2
;                                                                                                         (
;                                                                                                           64 -
;                                                                                                           b
;                                                                                                         )
;                                                                                                        ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (pure_result:
;                                                                                                           Prims.unit)
;                                                                                                         .
;                                                                                                           FStar.UInt64.v
;                                                                                                             hi
;                                                                                                            %
;                                                                                                           Prims.pow2
;                                                                                                             (
;                                                                                                               64 -
;                                                                                                               b
;                                                                                                             )
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             b
;                                                                                                            ==
;                                                                                                           FStar.UInt64.v
;                                                                                                             hi
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             b
;                                                                                                            %
;                                                                                                           (Prims.pow2
;                                                                                                             b
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             (
;                                                                                                               64 -
;                                                                                                               b
;                                                                                                             )
;                                                                                                           ) ==>
;                                                                                                           FStar.UInt64.v
;                                                                                                             pure_result
;                                                                                                            ==
;                                                                                                           any_result /\
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (pure_result:
;                                                                                                               Prims.unit)
;                                                                                                             .
;                                                                                                               FStar.UInt64.v
;                                                                                                                 pure_result
;                                                                                                                ==
;                                                                                                               any_result ==>
;                                                                                                               FStar.UInt64.v
;                                                                                                                 pure_result
;                                                                                                                ==
;                                                                                                               any_result /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (pure_result:
;                                                                                                                   Prims.unit)
;                                                                                                                 .
;                                                                                                                   FStar.UInt64.v
;                                                                                                                     pure_result
;                                                                                                                    ==
;                                                                                                                   any_result ==>
;                                                                                                                   64 -
;                                                                                                                   b >=
;                                                                                                                   0 /\
;                                                                                                                   64 -
;                                                                                                                   b <=
;                                                                                                                   64 /\
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (return_val:
;                                                                                                                       s:
;                                                                                                                       Prims.nat
;                                                                                                                         {
;                                                                                                                           s <=
;                                                                                                                           64
;                                                                                                                         })
;                                                                                                                     .
;                                                                                                                       return_val ==
;                                                                                                                       64 -
;                                                                                                                       b ==>
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (pure_result:
;                                                                                                                           Prims.unit)
;                                                                                                                         .
;                                                                                                                           FStar.UInt64.v
;                                                                                                                             lo
;                                                                                                                            /
;                                                                                                                           Prims.pow2
;                                                                                                                             (
;                                                                                                                               64 -
;                                                                                                                               b
;                                                                                                                             )
;                                                                                                                            <
;                                                                                                                           Prims.pow2
;                                                                                                                             (
;                                                                                                                               64 -
;                                                                                                                               (64 -
;                                                                                                                               b)
;                                                                                                                             )
;                                                                                                                            ==>
;                                                                                                                           (
;                                                                                                                             FStar.UInt.size
;                                                                                                                               b
;                                                                                                                               32
;                                                                                                                              ==>
;                                                                                                                             b >=
;                                                                                                                             0
;                                                                                                                           ) /\
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (any_result:
;                                                                                                                               FStar.UInt.uint_t
;                                                                                                                                 32
;                                                                                                                               )
;                                                                                                                             .
;                                                                                                                               b ==
;                                                                                                                               any_result ==>
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (any_result:
;                                                                                                                                   Prims.pos)
;                                                                                                                                 .
;                                                                                                                                   Prims.pow2
;                                                                                                                                     b
;                                                                                                                                    ==
;                                                                                                                                   any_result ==>
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (return_val:
;                                                                                                                                       Prims.pos)
;                                                                                                                                     .
;                                                                                                                                       return_val ==
;                                                                                                                                       Prims.pow2
;                                                                                                                                         b
;                                                                                                                                        ==>
;                                                                                                                                       Prims.pow2
;                                                                                                                                         b
;                                                                                                                                        ==
;                                                                                                                                       return_val ==>
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (any_result:
;                                                                                                                                           Prims.bool)
;                                                                                                                                         .
;                                                                                                                                           any_result <
;                                                                                                                                           Prims.pow2
;                                                                                                                                             b
;                                                                                                                                            ==
;                                                                                                                                           any_result ==>
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (any_result:
;                                                                                                                                               Prims.prop)
;                                                                                                                                             .
;                                                                                                                                               any_result <
;                                                                                                                                               Prims.pow2
;                                                                                                                                                 b
;                                                                                                                                                ==
;                                                                                                                                               any_result ==>
;                                                                                                                                               any_result <
;                                                                                                                                               Prims.pow2
;                                                                                                                                                 b
;                                                                                                                                                /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (pure_result:
;                                                                                                                                                   Prims.unit)
;                                                                                                                                                 .
;                                                                                                                                                   any_result <
;                                                                                                                                                   Prims.pow2
;                                                                                                                                                     b
;                                                                                                                                                    ==>
;                                                                                                                                                   (
;                                                                                                                                                     FStar.UInt.size
;                                                                                                                                                       (
;                                                                                                                                                         FStar.UInt64.v
;                                                                                                                                                           hi
; 
;                                                                                                                                                       )
;                                                                                                                                                       64
;                                                                                                                                                      ==>
;                                                                                                                                                     FStar.UInt64.v
;                                                                                                                                                       hi
;                                                                                                                                                      >=
;                                                                                                                                                     0
;                                                                                                                                                   ) /\
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (return_val:
;                                                                                                                                                       Prims.nat)
;                                                                                                                                                     .
;                                                                                                                                                       return_val ==
;                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                         hi
;                                                                                                                                                        ==>
;                                                                                                                                                       64 -
;                                                                                                                                                       b >=
;                                                                                                                                                       0 /\
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (return_val:
;                                                                                                                                                           Prims.nat)
;                                                                                                                                                         .
;                                                                                                                                                           return_val ==
;                                                                                                                                                           64 -
;                                                                                                                                                           b ==>
;                                                                                                                                                           (
;                                                                                                                                                             FStar.UInt.size
;                                                                                                                                                               b
;                                                                                                                                                               32
;                                                                                                                                                              ==>
;                                                                                                                                                             b >=
;                                                                                                                                                             0
;                                                                                                                                                           ) /\
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (any_result:
;                                                                                                                                                               FStar.UInt.uint_t
;                                                                                                                                                                 32
;                                                                                                                                                               )
;                                                                                                                                                             .
;                                                                                                                                                               b ==
;                                                                                                                                                               any_result ==>
;                                                                                                                                                               (
;                                                                                                                                                                 forall
;                                                                                                                                                                   (pure_result:
;                                                                                                                                                                   Prims.unit)
;                                                                                                                                                                 .
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     hi
;                                                                                                                                                                    %
;                                                                                                                                                                   Prims.pow2
;                                                                                                                                                                     (
;                                                                                                                                                                       64 -
;                                                                                                                                                                       b
;                                                                                                                                                                     )
;                                                                                                                                                                    *
;                                                                                                                                                                   Prims.pow2
;                                                                                                                                                                     b
;                                                                                                                                                                    <=
;                                                                                                                                                                   Prims.pow2
;                                                                                                                                                                     (
;                                                                                                                                                                       64 -
;                                                                                                                                                                       b +
;                                                                                                                                                                       b
;                                                                                                                                                                     )
;                                                                                                                                                                    -
;                                                                                                                                                                   Prims.pow2
;                                                                                                                                                                     b
;                                                                                                                                                                    ==>
;                                                                                                                                                                   FStar.UInt.size
;                                                                                                                                                                     (
;                                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                                         pure_result
;                                                                                                                                                                        +
;                                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                                         pure_result
; 
;                                                                                                                                                                     )
;                                                                                                                                                                     64
;                                                                                                                                                                    /\
;                                                                                                                                                                   (
;                                                                                                                                                                     forall
;                                                                                                                                                                       (pure_result:
;                                                                                                                                                                       FStar.UInt64.t)
;                                                                                                                                                                     .
;                                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                                         pure_result
;                                                                                                                                                                        +
;                                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                                         pure_result
;                                                                                                                                                                        =
;                                                                                                                                                                       FStar.UInt64.v
;                                                                                                                                                                         pure_result
;                                                                                                                                                                        ==>
;                                                                                                                                                                       pure_result ==
;                                                                                                                                                                       FStar.UInt64.add
;                                                                                                                                                                         (
;                                                                                                                                                                           FStar.UInt64.shift_left
;                                                                                                                                                                             hi
;                                                                                                                                                                             s
; 
;                                                                                                                                                                         )
;                                                                                                                                                                         (
;                                                                                                                                                                           FStar.UInt64.shift_right
;                                                                                                                                                                             lo
;                                                                                                                                                                             (
;                                                                                                                                                                               FStar.UInt32.sub
;                                                                                                                                                                                 FStar.UInt128.u32_64
;                                                                                                                                                                                 s
; 
;                                                                                                                                                                             )
; 
;                                                                                                                                                                         )
;                                                                                                                                                                        ==>
;                                                                                                                                                                       (
;                                                                                                                                                                         forall
;                                                                                                                                                                           (return_val:
;                                                                                                                                                                           FStar.UInt64.t)
;                                                                                                                                                                         .
;                                                                                                                                                                           return_val ==
;                                                                                                                                                                           pure_result ==>
;                                                                                                                                                                           p
;                                                                                                                                                                             return_val
; 
;                                                                                                                                                                       )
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
;                                                   )))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_u64_shift_left’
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
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (FStar.UInt64.t Dummy_value))
       (HasType @x2 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(553,105-566,18)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(553,105-566,18)
             (FStar.UInt.size (FStar.UInt32.v @x2) (BoxInt 32)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(553,48-553,57)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(553,105-566,18)
             (>= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
               (= @x4 (FStar.UInt32.v @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(553,105-566,18)
                  (= (Prims.pow2 (FStar.UInt32.v @x2)) @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.pos)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                     (= @x6 (Prims.pow2 (FStar.UInt32.v @x2)))
                     ;; def=FStar.UInt128.fst(553,21-553,101); use=FStar.UInt128.fst(553,105-566,18)
                     (= (Prims.pow2 (FStar.UInt32.v @x2)) @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.int)
                        ;; def=FStar.UInt128.fst(553,21-553,101); use=FStar.UInt128.fst(553,105-566,18)
                        (=
                         (Prims.op_Star (FStar.UInt64.v @x0) (Prims.pow2 (FStar.UInt32.v @x2)))
                         @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(553,105-566,18)
                         (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(553,61-553,68)
                         (or
                          label_2
                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(553,105-566,18)
                          (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nonzero)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                            (= @x8 (Prims.pow2 (BoxInt 64))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.int)
                               ;; def=FStar.UInt128.fst(553,21-553,101); use=FStar.UInt128.fst(553,105-566,18)
                               (=
                                (Prims.op_Modulus
                                 (Prims.op_Star
                                  (FStar.UInt64.v @x0)
                                  (Prims.pow2 (FStar.UInt32.v @x2)))
                                 (Prims.pow2 (BoxInt 64)))
                                @x9))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(553,87-553,101)
                               (or
                                label_3
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(553,105-566,18)
                                (>=
                                 (BoxInt_proj_0
                                  (BoxInt
                                   (-
                                    (BoxInt_proj_0 (BoxInt 64))
                                    (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.nat)
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                   (=
                                    @x10
                                    (BoxInt
                                     (-
                                      (BoxInt_proj_0 (BoxInt 64))
                                      (BoxInt_proj_0 (FStar.UInt32.v @x2))))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.pos)
                                      ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(553,105-566,18)
                                      (=
                                       (Prims.pow2
                                        (BoxInt
                                         (-
                                          (BoxInt_proj_0 (BoxInt 64))
                                          (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
                                       @x11)
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(553,105-566,18)
                                      (>
                                       (BoxInt_proj_0
                                        (Prims.pow2
                                         (BoxInt
                                          (-
                                           (BoxInt_proj_0 (BoxInt 64))
                                           (BoxInt_proj_0 (FStar.UInt32.v @x2))))))
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(553,82-553,101)
                                     (or
                                      label_4
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(553,105-566,18)
                                      (not
                                       (=
                                        (Prims.pow2
                                         (BoxInt
                                          (-
                                           (BoxInt_proj_0 (BoxInt 64))
                                           (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
                                        (BoxInt 0)))))
                                    :qid @query.9)))
                                 :qid @query.8))))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
           ;; def=FStar.UInt128.fst(552,12-552,26); use=FStar.UInt128.fst(553,105-566,18)
           (not (= (FStar.UInt32.v @x2) (BoxInt 0)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(553,105-566,18)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_5 (HasType @x4 (FStar.UInt64.t Dummy_value)))
               ;; def=FStar.UInt128.fst(553,21-553,101); use=FStar.UInt128.fst(553,105-566,18)
               (or
                label_6
                ;; def=FStar.UInt128.fst(553,21-553,101); use=FStar.UInt128.fst(553,105-566,18)
                (=
                 (FStar.UInt64.v @x4)
                 (BoxInt
                  (+
                   (BoxInt_proj_0
                    (Prims.op_Modulus
                     (Prims.op_Star (FStar.UInt64.v @x0) (Prims.pow2 (FStar.UInt32.v @x2)))
                     (Prims.pow2 (BoxInt 64))))
                   (BoxInt_proj_0
                    (Prims.op_Division
                     (FStar.UInt64.v @x1)
                     (Prims.pow2
                      (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 (FStar.UInt32.v @x2))))))))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(553,105-566,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(553,105-566,18)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(553,105-566,18)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(553,105-566,18)
                (ApplyTT @x3 @x4)))
             :qid @query.11)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(554,17-554,27)
          (and
           ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt128.fst(554,17-554,27)
           (or
            label_7
            ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt128.fst(554,17-554,27)
            (< (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 64))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(554,17-554,27)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.UInt64.t Dummy_value))
               ;; def=FStar.UInt64.fsti(214,21-214,67); use=FStar.UInt128.fst(554,17-554,27)
               (=
                (FStar.UInt.shift_left (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt32.v @x2))
                (FStar.UInt64.v @x4))
               ;; def=FStar.UInt128.fst(554,6-554,32); use=FStar.UInt128.fst(554,6-554,32)
               (= (FStar.UInt64.shift_left @x0 @x2) @x4))
              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(555,36-555,39)
              (and
               ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(555,36-555,39)
               (or
                label_8
                ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(555,36-555,39)
                (Valid
                 ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(555,36-555,39)
                 (FStar.UInt.size
                  (BoxInt
                   (-
                    (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt128.u32_64 Dummy_value)))
                    (BoxInt_proj_0 (FStar.UInt32.v @x2))))
                  (BoxInt 32))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(555,36-555,39)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.UInt32.t Dummy_value))
                   ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt128.fst(555,36-555,39)
                   (=
                    (BoxInt
                     (-
                      (BoxInt_proj_0 (FStar.UInt32.v (FStar.UInt128.u32_64 Dummy_value)))
                      (BoxInt_proj_0 (FStar.UInt32.v @x2))))
                    (FStar.UInt32.v @x5))
                   ;; def=FStar.UInt64.fsti(207,23-207,24); use=FStar.UInt128.fst(553,105-566,18)
                   (= (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2) @x5))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(555,16-555,27)
                  (and
                   ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt128.fst(555,16-555,27)
                   (or
                    label_9
                    ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt128.fst(555,16-555,27)
                    (<
                     (BoxInt_proj_0
                      (FStar.UInt32.v (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2)))
                     (BoxInt_proj_0 (BoxInt 64))))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(555,16-555,27)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (FStar.UInt64.t Dummy_value))
                       ;; def=FStar.UInt64.fsti(209,21-209,68); use=FStar.UInt128.fst(555,16-555,27)
                       (=
                        (FStar.UInt.shift_right
                         (BoxInt 64)
                         (FStar.UInt64.v @x1)
                         (FStar.UInt32.v (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2)))
                        (FStar.UInt64.v @x6))
                       ;; def=FStar.UInt128.fst(555,6-555,49); use=FStar.UInt128.fst(555,6-555,49)
                       (=
                        (FStar.UInt64.shift_right
                         @x1
                         (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2))
                        @x6))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.UInt128.fst(553,105-566,18)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.UInt.uint_t (BoxInt 32)))
                          ;; def=FStar.UInt128.fst(556,6-556,17); use=FStar.UInt128.fst(556,6-556,17)
                          (= (FStar.UInt32.v @x2) @x7))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(557,31-557,39)
                          (or
                           label_10
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(557,31-557,39)
                           (>=
                            (BoxInt_proj_0
                             (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7))))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                              (= @x8 (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7)))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.pos)
                                 ;; def=Prims.fst(659,23-659,30); use=FStar.UInt128.fst(557,24-557,39)
                                 (=
                                  (Prims.pow2
                                   (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7))))
                                  @x9))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                (and
                                 (implies
                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(557,26-557,39)
                                  (>
                                   (BoxInt_proj_0
                                    (Prims.pow2
                                     (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7)))))
                                   (BoxInt_proj_0 (BoxInt 0)))
                                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(557,26-557,39)
                                  (or
                                   label_11
                                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(557,26-557,39)
                                   (not
                                    (=
                                     (Prims.pow2
                                      (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7))))
                                     (BoxInt 0)))))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.nonzero)
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                     (=
                                      @x10
                                      (Prims.pow2
                                       (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7)))))
                                     ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                     (=
                                      (Prims.pow2
                                       (BoxInt (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7))))
                                      @x10))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.int)
                                        ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                        (=
                                         (Prims.op_Modulus
                                          (FStar.UInt64.v @x0)
                                          (Prims.pow2
                                           (BoxInt
                                            (- (BoxInt_proj_0 (BoxInt 64)) (BoxInt_proj_0 @x7)))))
                                         @x11))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                       (and
                                        (implies
                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(557,47-557,48)
                                         (Valid
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(557,47-557,48)
                                          (FStar.UInt.size @x7 (BoxInt 32)))
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(557,47-557,48)
                                         (or
                                          label_12
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(557,47-557,48)
                                          (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0)))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType @x12 (FStar.UInt.uint_t (BoxInt 32)))
                                            ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(553,105-566,18)
                                            (= @x7 @x12))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType @x13 Prims.pos)
                                               ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(557,42-557,48)
                                               (= (Prims.pow2 @x7) @x13))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 Prims.pos)
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                  (= @x14 (Prims.pow2 @x7))
                                                  ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                                  (= (Prims.pow2 @x7) @x14))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x15 Prims.int)
                                                     ;; def=FStar.UInt128.fst(557,6-557,48); use=FStar.UInt128.fst(557,6-557,48)
                                                     (=
                                                      (Prims.op_Star
                                                       (Prims.op_Modulus
                                                        (FStar.UInt64.v @x0)
                                                        (Prims.pow2
                                                         (BoxInt
                                                          (-
                                                           (BoxInt_proj_0 (BoxInt 64))
                                                           (BoxInt_proj_0 @x7)))))
                                                       (Prims.pow2 @x7))
                                                      @x15))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                    (and
                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(558,30-558,38)
                                                     (or
                                                      label_13
                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(558,30-558,38)
                                                      (>=
                                                       (BoxInt_proj_0
                                                        (BoxInt
                                                         (-
                                                          (BoxInt_proj_0 (BoxInt 64))
                                                          (BoxInt_proj_0 @x7))))
                                                       (BoxInt_proj_0 (BoxInt 0))))
                                                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.nat)
                                                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                         (=
                                                          @x16
                                                          (BoxInt
                                                           (-
                                                            (BoxInt_proj_0 (BoxInt 64))
                                                            (BoxInt_proj_0 @x7)))))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                        (forall ((@x17 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x17 Prims.pos)
                                                            ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(558,23-558,38)
                                                            (=
                                                             (Prims.pow2
                                                              (BoxInt
                                                               (-
                                                                (BoxInt_proj_0 (BoxInt 64))
                                                                (BoxInt_proj_0 @x7))))
                                                             @x17))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                           (and
                                                            (implies
                                                             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(558,25-558,38)
                                                             (>
                                                              (BoxInt_proj_0
                                                               (Prims.pow2
                                                                (BoxInt
                                                                 (-
                                                                  (BoxInt_proj_0 (BoxInt 64))
                                                                  (BoxInt_proj_0 @x7)))))
                                                              (BoxInt_proj_0 (BoxInt 0)))
                                                             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(558,25-558,38)
                                                             (or
                                                              label_14
                                                              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(558,25-558,38)
                                                              (not
                                                               (=
                                                                (Prims.pow2
                                                                 (BoxInt
                                                                  (-
                                                                   (BoxInt_proj_0 (BoxInt 64))
                                                                   (BoxInt_proj_0 @x7))))
                                                                (BoxInt 0)))))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                            (forall ((@x18 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x18 Prims.nonzero)
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                (=
                                                                 @x18
                                                                 (Prims.pow2
                                                                  (BoxInt
                                                                   (-
                                                                    (BoxInt_proj_0 (BoxInt 64))
                                                                    (BoxInt_proj_0 @x7)))))
                                                                ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                                                (=
                                                                 (Prims.pow2
                                                                  (BoxInt
                                                                   (-
                                                                    (BoxInt_proj_0 (BoxInt 64))
                                                                    (BoxInt_proj_0 @x7))))
                                                                 @x18))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 Prims.int)
                                                                   ;; def=FStar.UInt128.fst(558,6-558,38); use=FStar.UInt128.fst(558,6-558,38)
                                                                   (=
                                                                    (Prims.op_Division
                                                                     (FStar.UInt64.v @x1)
                                                                     (Prims.pow2
                                                                      (BoxInt
                                                                       (-
                                                                        (BoxInt_proj_0 (BoxInt 64))
                                                                        (BoxInt_proj_0 @x7)))))
                                                                    @x19))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                  (and
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(559,17-559,23)
                                                                   (or
                                                                    label_15
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(559,17-559,23)
                                                                    (>=
                                                                     (BoxInt_proj_0
                                                                      (BoxInt
                                                                       (-
                                                                        (BoxInt_proj_0 (BoxInt 64))
                                                                        (BoxInt_proj_0 @x7))))
                                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x20 Prims.nat)
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                       (=
                                                                        @x20
                                                                        (BoxInt
                                                                         (-
                                                                          (BoxInt_proj_0 (BoxInt 64))
                                                                          (BoxInt_proj_0 @x7)))))
                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                      (and
                                                                       (implies
                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(559,24-559,25)
                                                                        (Valid
                                                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(559,24-559,25)
                                                                         (FStar.UInt.size
                                                                          @x7
                                                                          (BoxInt 32)))
                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(559,24-559,25)
                                                                        (or
                                                                         label_16
                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(559,24-559,25)
                                                                         (>=
                                                                          (BoxInt_proj_0 @x7)
                                                                          (BoxInt_proj_0 (BoxInt 0)))))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x21
                                                                            (FStar.UInt.uint_t
                                                                             (BoxInt 32)))
                                                                           ;; def=FStar.Math.Lemmas.fsti(154,24-154,25); use=FStar.UInt128.fst(553,105-566,18)
                                                                           (= @x7 @x21))
                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(559,7-559,16)
                                                                          (forall ((@x22 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x22
                                                                               Prims.unit)
                                                                              ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(559,7-559,16)
                                                                              (=
                                                                               (Prims.op_Star
                                                                                (Prims.pow2
                                                                                 (BoxInt
                                                                                  (-
                                                                                   (BoxInt_proj_0
                                                                                    (BoxInt 64))
                                                                                   (BoxInt_proj_0
                                                                                    @x7))))
                                                                                (Prims.pow2 @x7))
                                                                               (Prims.pow2
                                                                                (BoxInt
                                                                                 (+
                                                                                  (BoxInt_proj_0
                                                                                   (BoxInt
                                                                                    (-
                                                                                     (BoxInt_proj_0
                                                                                      (BoxInt 64))
                                                                                     (BoxInt_proj_0
                                                                                      @x7))))
                                                                                  (BoxInt_proj_0 @x7))))))
                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                             (and
                                                                              (implies
                                                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(560,10-560,20)
                                                                               (Valid
                                                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(560,10-560,20)
                                                                                (FStar.UInt.size
                                                                                 (FStar.UInt64.v @x0)
                                                                                 (BoxInt 64)))
                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,10-560,20)
                                                                               (or
                                                                                label_17
                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,10-560,20)
                                                                                (>=
                                                                                 (BoxInt_proj_0
                                                                                  (FStar.UInt64.v
                                                                                   @x0))
                                                                                 (BoxInt_proj_0
                                                                                  (BoxInt 0)))))
                                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                              (forall ((@x23 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x23
                                                                                   Prims.nat)
                                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                  (=
                                                                                   @x23
                                                                                   (FStar.UInt64.v
                                                                                    @x0)))
                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                 (and
                                                                                  (implies
                                                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(560,27-560,28)
                                                                                   (Valid
                                                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(560,27-560,28)
                                                                                    (FStar.UInt.size
                                                                                     @x7
                                                                                     (BoxInt 32)))
                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,27-560,28)
                                                                                   (or
                                                                                    label_18
                                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,27-560,28)
                                                                                    (>=
                                                                                     (BoxInt_proj_0
                                                                                      @x7)
                                                                                     (BoxInt_proj_0
                                                                                      (BoxInt 0)))))
                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                  (forall
                                                                                    ((@x24 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x24
                                                                                       (FStar.UInt.uint_t
                                                                                        (BoxInt 32)))
                                                                                      ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(553,105-566,18)
                                                                                      (= @x7 @x24))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                     (forall
                                                                                       ((@x25 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x25
                                                                                          Prims.pos)
                                                                                         ;; def=FStar.UInt128.fst(221,22-560,29); use=FStar.UInt128.fst(553,105-566,18)
                                                                                         (=
                                                                                          (Prims.pow2
                                                                                           @x7)
                                                                                          @x25))
                                                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                        (and
                                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,36-560,42)
                                                                                         (or
                                                                                          label_19
                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(560,36-560,42)
                                                                                          (>=
                                                                                           (BoxInt_proj_0
                                                                                            (BoxInt
                                                                                             (-
                                                                                              (BoxInt_proj_0
                                                                                               (BoxInt
                                                                                                64))
                                                                                              (BoxInt_proj_0
                                                                                               @x7))))
                                                                                           (BoxInt_proj_0
                                                                                            (BoxInt
                                                                                             0))))
                                                                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                                         (forall
                                                                                           ((@x26
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x26
                                                                                              Prims.nat)
                                                                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                             (=
                                                                                              @x26
                                                                                              (BoxInt
                                                                                               (-
                                                                                                (BoxInt_proj_0
                                                                                                 (BoxInt
                                                                                                  64))
                                                                                                (BoxInt_proj_0
                                                                                                 @x7)))))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                            (forall
                                                                                              ((@x27
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x27
                                                                                                 Prims.pos)
                                                                                                ;; def=FStar.UInt128.fst(221,32-560,43); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                (=
                                                                                                 (Prims.pow2
                                                                                                  (BoxInt
                                                                                                   (-
                                                                                                    (BoxInt_proj_0
                                                                                                     (BoxInt
                                                                                                      64))
                                                                                                    (BoxInt_proj_0
                                                                                                     @x7))))
                                                                                                 @x27))
                                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(560,2-560,9)
                                                                                               (forall
                                                                                                 ((@x28
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x28
                                                                                                    Prims.unit)
                                                                                                   ;; def=FStar.UInt128.fst(222,8-222,45); use=FStar.UInt128.fst(560,2-560,9)
                                                                                                   (=
                                                                                                    (Prims.op_Star
                                                                                                     (Prims.op_Modulus
                                                                                                      (FStar.UInt64.v
                                                                                                       @x0)
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        (-
                                                                                                         (BoxInt_proj_0
                                                                                                          (BoxInt
                                                                                                           64))
                                                                                                         (BoxInt_proj_0
                                                                                                          @x7)))))
                                                                                                     (Prims.pow2
                                                                                                      @x7))
                                                                                                    (Prims.op_Modulus
                                                                                                     (Prims.op_Star
                                                                                                      (FStar.UInt64.v
                                                                                                       @x0)
                                                                                                      (Prims.pow2
                                                                                                       @x7))
                                                                                                     (Prims.op_Star
                                                                                                      (Prims.pow2
                                                                                                       @x7)
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        (-
                                                                                                         (BoxInt_proj_0
                                                                                                          (BoxInt
                                                                                                           64))
                                                                                                         (BoxInt_proj_0
                                                                                                          @x7))))))))
                                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(561,2-561,8)
                                                                                                  (and
                                                                                                   ;; def=FStar.UInt128.fst(561,9-561,31); use=FStar.UInt128.fst(561,2-561,8)
                                                                                                   (or
                                                                                                    label_20
                                                                                                    ;; def=FStar.UInt128.fst(561,9-561,31); use=FStar.UInt128.fst(561,2-561,8)
                                                                                                    (=
                                                                                                     (FStar.UInt64.v
                                                                                                      @x4)
                                                                                                     @x15))
                                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(561,2-561,8)
                                                                                                   (forall
                                                                                                     ((@x29
                                                                                                       Term))
                                                                                                    (! (implies
                                                                                                      (and
                                                                                                       (HasType
                                                                                                        @x29
                                                                                                        Prims.unit)
                                                                                                       ;; def=FStar.UInt128.fst(561,9-561,31); use=FStar.UInt128.fst(561,2-561,8)
                                                                                                       (=
                                                                                                        (FStar.UInt64.v
                                                                                                         @x4)
                                                                                                        @x15))
                                                                                                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(562,2-562,8)
                                                                                                      (and
                                                                                                       ;; def=FStar.UInt128.fst(562,9-562,29); use=FStar.UInt128.fst(562,2-562,8)
                                                                                                       (or
                                                                                                        label_21
                                                                                                        ;; def=FStar.UInt128.fst(562,9-562,29); use=FStar.UInt128.fst(562,2-562,8)
                                                                                                        (=
                                                                                                         (FStar.UInt64.v
                                                                                                          @x6)
                                                                                                         @x19))
                                                                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(562,2-562,8)
                                                                                                       (forall
                                                                                                         ((@x30
                                                                                                           Term))
                                                                                                        (! (implies
                                                                                                          (and
                                                                                                           (HasType
                                                                                                            @x30
                                                                                                            Prims.unit)
                                                                                                           ;; def=FStar.UInt128.fst(562,9-562,29); use=FStar.UInt128.fst(562,2-562,8)
                                                                                                           (=
                                                                                                            (FStar.UInt64.v
                                                                                                             @x6)
                                                                                                            @x19))
                                                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                          (and
                                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(563,28-563,34)
                                                                                                           (or
                                                                                                            label_22
                                                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(563,28-563,34)
                                                                                                            (>=
                                                                                                             (BoxInt_proj_0
                                                                                                              (BoxInt
                                                                                                               (-
                                                                                                                (BoxInt_proj_0
                                                                                                                 (BoxInt
                                                                                                                  64))
                                                                                                                (BoxInt_proj_0
                                                                                                                 @x7))))
                                                                                                             (BoxInt_proj_0
                                                                                                              (BoxInt
                                                                                                               0))))
                                                                                                           ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(563,28-563,34)
                                                                                                           (or
                                                                                                            label_23
                                                                                                            ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(563,28-563,34)
                                                                                                            (<=
                                                                                                             (BoxInt_proj_0
                                                                                                              (BoxInt
                                                                                                               (-
                                                                                                                (BoxInt_proj_0
                                                                                                                 (BoxInt
                                                                                                                  64))
                                                                                                                (BoxInt_proj_0
                                                                                                                 @x7))))
                                                                                                             (BoxInt_proj_0
                                                                                                              (BoxInt
                                                                                                               64))))
                                                                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                           (forall
                                                                                                             ((@x31
                                                                                                               Term))
                                                                                                            (! (implies
                                                                                                              (and
                                                                                                               (HasType
                                                                                                                @x31
                                                                                                                Tm_refine_8634b8cea33f1f5cba1ac603ce991931)
                                                                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                               (=
                                                                                                                @x31
                                                                                                                (BoxInt
                                                                                                                 (-
                                                                                                                  (BoxInt_proj_0
                                                                                                                   (BoxInt
                                                                                                                    64))
                                                                                                                  (BoxInt_proj_0
                                                                                                                   @x7)))))
                                                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(563,2-563,16)
                                                                                                              (forall
                                                                                                                ((@x32
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x32
                                                                                                                   Prims.unit)
                                                                                                                  ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(563,2-563,16)
                                                                                                                  (<
                                                                                                                   (BoxInt_proj_0
                                                                                                                    (Prims.op_Division
                                                                                                                     (FStar.UInt64.v
                                                                                                                      @x1)
                                                                                                                     (Prims.pow2
                                                                                                                      (BoxInt
                                                                                                                       (-
                                                                                                                        (BoxInt_proj_0
                                                                                                                         (BoxInt
                                                                                                                          64))
                                                                                                                        (BoxInt_proj_0
                                                                                                                         @x7))))))
                                                                                                                   (BoxInt_proj_0
                                                                                                                    (Prims.pow2
                                                                                                                     (BoxInt
                                                                                                                      (-
                                                                                                                       (BoxInt_proj_0
                                                                                                                        (BoxInt
                                                                                                                         64))
                                                                                                                       (BoxInt_proj_0
                                                                                                                        (BoxInt
                                                                                                                         (-
                                                                                                                          (BoxInt_proj_0
                                                                                                                           (BoxInt
                                                                                                                            64))
                                                                                                                          (BoxInt_proj_0
                                                                                                                           @x7))))))))))
                                                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                 (and
                                                                                                                  (implies
                                                                                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(564,23-564,24)
                                                                                                                   (Valid
                                                                                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(564,23-564,24)
                                                                                                                    (FStar.UInt.size
                                                                                                                     @x7
                                                                                                                     (BoxInt
                                                                                                                      32)))
                                                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(564,23-564,24)
                                                                                                                   (or
                                                                                                                    label_24
                                                                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(564,23-564,24)
                                                                                                                    (>=
                                                                                                                     (BoxInt_proj_0
                                                                                                                      @x7)
                                                                                                                     (BoxInt_proj_0
                                                                                                                      (BoxInt
                                                                                                                       0)))))
                                                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                  (forall
                                                                                                                    ((@x33
                                                                                                                      Term))
                                                                                                                   (! (implies
                                                                                                                     (and
                                                                                                                      (HasType
                                                                                                                       @x33
                                                                                                                       (FStar.UInt.uint_t
                                                                                                                        (BoxInt
                                                                                                                         32)))
                                                                                                                      ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                      (=
                                                                                                                       @x7
                                                                                                                       @x33))
                                                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                     (forall
                                                                                                                       ((@x34
                                                                                                                         Term))
                                                                                                                      (! (implies
                                                                                                                        (and
                                                                                                                         (HasType
                                                                                                                          @x34
                                                                                                                          Prims.pos)
                                                                                                                         ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(564,18-564,24)
                                                                                                                         (=
                                                                                                                          (Prims.pow2
                                                                                                                           @x7)
                                                                                                                          @x34))
                                                                                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                        (forall
                                                                                                                          ((@x35
                                                                                                                            Term))
                                                                                                                         (! (implies
                                                                                                                           (and
                                                                                                                            (HasType
                                                                                                                             @x35
                                                                                                                             Prims.pos)
                                                                                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                            (=
                                                                                                                             @x35
                                                                                                                             (Prims.pow2
                                                                                                                              @x7))
                                                                                                                            ;; def=FStar.UInt128.fst(553,105-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                            (=
                                                                                                                             (Prims.pow2
                                                                                                                              @x7)
                                                                                                                             @x35))
                                                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                           (forall
                                                                                                                             ((@x36
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (and
                                                                                                                               (HasType
                                                                                                                                @x36
                                                                                                                                Prims.bool)
                                                                                                                               ;; def=Prims.fst(165,9-165,10); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                               (=
                                                                                                                                (Prims.op_LessThan
                                                                                                                                 @x19
                                                                                                                                 (Prims.pow2
                                                                                                                                  @x7))
                                                                                                                                @x36))
                                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                              (forall
                                                                                                                                ((@x37
                                                                                                                                  Term))
                                                                                                                               (! (implies
                                                                                                                                 (and
                                                                                                                                  (HasType
                                                                                                                                   @x37
                                                                                                                                   Prims.prop)
                                                                                                                                  ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                  (=
                                                                                                                                   (Prims.b2t
                                                                                                                                    (Prims.op_LessThan
                                                                                                                                     @x19
                                                                                                                                     (Prims.pow2
                                                                                                                                      @x7)))
                                                                                                                                   @x37))
                                                                                                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(564,2-564,8)
                                                                                                                                 (and
                                                                                                                                  ;; def=FStar.UInt128.fst(564,9-564,25); use=FStar.UInt128.fst(564,2-564,8)
                                                                                                                                  (or
                                                                                                                                   label_25
                                                                                                                                   ;; def=FStar.UInt128.fst(564,9-564,25); use=FStar.UInt128.fst(564,2-564,8)
                                                                                                                                   (<
                                                                                                                                    (BoxInt_proj_0
                                                                                                                                     @x19)
                                                                                                                                    (BoxInt_proj_0
                                                                                                                                     (Prims.pow2
                                                                                                                                      @x7))))
                                                                                                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(564,2-564,8)
                                                                                                                                  (forall
                                                                                                                                    ((@x38
                                                                                                                                      Term))
                                                                                                                                   (! (implies
                                                                                                                                     (and
                                                                                                                                      (HasType
                                                                                                                                       @x38
                                                                                                                                       Prims.unit)
                                                                                                                                      ;; def=FStar.UInt128.fst(564,9-564,25); use=FStar.UInt128.fst(564,2-564,8)
                                                                                                                                      (<
                                                                                                                                       (BoxInt_proj_0
                                                                                                                                        @x19)
                                                                                                                                       (BoxInt_proj_0
                                                                                                                                        (Prims.pow2
                                                                                                                                         @x7))))
                                                                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                     (and
                                                                                                                                      (implies
                                                                                                                                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(565,15-565,25)
                                                                                                                                       (Valid
                                                                                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(565,15-565,25)
                                                                                                                                        (FStar.UInt.size
                                                                                                                                         (FStar.UInt64.v
                                                                                                                                          @x0)
                                                                                                                                         (BoxInt
                                                                                                                                          64)))
                                                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,15-565,25)
                                                                                                                                       (or
                                                                                                                                        label_26
                                                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,15-565,25)
                                                                                                                                        (>=
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          (FStar.UInt64.v
                                                                                                                                           @x0))
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          (BoxInt
                                                                                                                                           0)))))
                                                                                                                                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                      (forall
                                                                                                                                        ((@x39
                                                                                                                                          Term))
                                                                                                                                       (! (implies
                                                                                                                                         (and
                                                                                                                                          (HasType
                                                                                                                                           @x39
                                                                                                                                           Prims.nat)
                                                                                                                                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                          (=
                                                                                                                                           @x39
                                                                                                                                           (FStar.UInt64.v
                                                                                                                                            @x0)))
                                                                                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                         (and
                                                                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,26-565,34)
                                                                                                                                          (or
                                                                                                                                           label_27
                                                                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,26-565,34)
                                                                                                                                           (>=
                                                                                                                                            (BoxInt_proj_0
                                                                                                                                             (BoxInt
                                                                                                                                              (-
                                                                                                                                               (BoxInt_proj_0
                                                                                                                                                (BoxInt
                                                                                                                                                 64))
                                                                                                                                               (BoxInt_proj_0
                                                                                                                                                @x7))))
                                                                                                                                            (BoxInt_proj_0
                                                                                                                                             (BoxInt
                                                                                                                                              0))))
                                                                                                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                          (forall
                                                                                                                                            ((@x40
                                                                                                                                              Term))
                                                                                                                                           (! (implies
                                                                                                                                             (and
                                                                                                                                              (HasType
                                                                                                                                               @x40
                                                                                                                                               Prims.nat)
                                                                                                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                              (=
                                                                                                                                               @x40
                                                                                                                                               (BoxInt
                                                                                                                                                (-
                                                                                                                                                 (BoxInt_proj_0
                                                                                                                                                  (BoxInt
                                                                                                                                                   64))
                                                                                                                                                 (BoxInt_proj_0
                                                                                                                                                  @x7)))))
                                                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                             (and
                                                                                                                                              (implies
                                                                                                                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(565,35-565,36)
                                                                                                                                               (Valid
                                                                                                                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(565,35-565,36)
                                                                                                                                                (FStar.UInt.size
                                                                                                                                                 @x7
                                                                                                                                                 (BoxInt
                                                                                                                                                  32)))
                                                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,35-565,36)
                                                                                                                                               (or
                                                                                                                                                label_28
                                                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(565,35-565,36)
                                                                                                                                                (>=
                                                                                                                                                 (BoxInt_proj_0
                                                                                                                                                  @x7)
                                                                                                                                                 (BoxInt_proj_0
                                                                                                                                                  (BoxInt
                                                                                                                                                   0)))))
                                                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                              (forall
                                                                                                                                                ((@x41
                                                                                                                                                  Term))
                                                                                                                                               (! (implies
                                                                                                                                                 (and
                                                                                                                                                  (HasType
                                                                                                                                                   @x41
                                                                                                                                                   (FStar.UInt.uint_t
                                                                                                                                                    (BoxInt
                                                                                                                                                     32)))
                                                                                                                                                  ;; def=FStar.UInt128.fst(538,38-556,7); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                                  (=
                                                                                                                                                   @x7
                                                                                                                                                   @x41))
                                                                                                                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(565,2-565,14)
                                                                                                                                                 (forall
                                                                                                                                                   ((@x42
                                                                                                                                                     Term))
                                                                                                                                                  (! (implies
                                                                                                                                                    (and
                                                                                                                                                     (HasType
                                                                                                                                                      @x42
                                                                                                                                                      Prims.unit)
                                                                                                                                                     ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(565,2-565,14)
                                                                                                                                                     (<=
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       (Prims.op_Star
                                                                                                                                                        (Prims.op_Modulus
                                                                                                                                                         (FStar.UInt64.v
                                                                                                                                                          @x0)
                                                                                                                                                         (Prims.pow2
                                                                                                                                                          (BoxInt
                                                                                                                                                           (-
                                                                                                                                                            (BoxInt_proj_0
                                                                                                                                                             (BoxInt
                                                                                                                                                              64))
                                                                                                                                                            (BoxInt_proj_0
                                                                                                                                                             @x7)))))
                                                                                                                                                        (Prims.pow2
                                                                                                                                                         @x7)))
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       (BoxInt
                                                                                                                                                        (-
                                                                                                                                                         (BoxInt_proj_0
                                                                                                                                                          (Prims.pow2
                                                                                                                                                           (BoxInt
                                                                                                                                                            (+
                                                                                                                                                             (BoxInt_proj_0
                                                                                                                                                              (BoxInt
                                                                                                                                                               (-
                                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                                 (BoxInt
                                                                                                                                                                  64))
                                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                                 @x7))))
                                                                                                                                                             (BoxInt_proj_0
                                                                                                                                                              @x7)))))
                                                                                                                                                         (BoxInt_proj_0
                                                                                                                                                          (Prims.pow2
                                                                                                                                                           @x7)))))))
                                                                                                                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                    (and
                                                                                                                                                     ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                     (or
                                                                                                                                                      label_29
                                                                                                                                                      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                      (Valid
                                                                                                                                                       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                       (FStar.UInt.size
                                                                                                                                                        (BoxInt
                                                                                                                                                         (+
                                                                                                                                                          (BoxInt_proj_0
                                                                                                                                                           (FStar.UInt64.v
                                                                                                                                                            @x4))
                                                                                                                                                          (BoxInt_proj_0
                                                                                                                                                           (FStar.UInt64.v
                                                                                                                                                            @x6))))
                                                                                                                                                        (BoxInt
                                                                                                                                                         64))))
                                                                                                                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                     (forall
                                                                                                                                                       ((@x43
                                                                                                                                                         Term))
                                                                                                                                                      (! (implies
                                                                                                                                                        (and
                                                                                                                                                         (HasType
                                                                                                                                                          @x43
                                                                                                                                                          (FStar.UInt64.t
                                                                                                                                                           Dummy_value))
                                                                                                                                                         ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt128.fst(566,6-566,9)
                                                                                                                                                         (=
                                                                                                                                                          (BoxInt
                                                                                                                                                           (+
                                                                                                                                                            (BoxInt_proj_0
                                                                                                                                                             (FStar.UInt64.v
                                                                                                                                                              @x4))
                                                                                                                                                            (BoxInt_proj_0
                                                                                                                                                             (FStar.UInt64.v
                                                                                                                                                              @x6))))
                                                                                                                                                          (FStar.UInt64.v
                                                                                                                                                           @x43))
                                                                                                                                                         ;; def=FStar.UInt128.fst(551,70-566,18); use=FStar.UInt128.fst(553,105-566,18)
                                                                                                                                                         (=
                                                                                                                                                          @x43
                                                                                                                                                          (FStar.UInt64.add
                                                                                                                                                           (FStar.UInt64.shift_left
                                                                                                                                                            @x0
                                                                                                                                                            @x2)
                                                                                                                                                           (FStar.UInt64.shift_right
                                                                                                                                                            @x1
                                                                                                                                                            (FStar.UInt32.sub
                                                                                                                                                             (FStar.UInt128.u32_64
                                                                                                                                                              Dummy_value)
                                                                                                                                                             @x2)))))
                                                                                                                                                        ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                        (forall
                                                                                                                                                          ((@x44
                                                                                                                                                            Term))
                                                                                                                                                         (! (implies
                                                                                                                                                           (and
                                                                                                                                                            (HasType
                                                                                                                                                             @x44
                                                                                                                                                             (FStar.UInt64.t
                                                                                                                                                              Dummy_value))
                                                                                                                                                            ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                                                                                                                            (=
                                                                                                                                                             @x44
                                                                                                                                                             @x43))
                                                                                                                                                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                           (Valid
                                                                                                                                                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                            (ApplyTT
                                                                                                                                                             @x3
                                                                                                                                                             @x44)))
                                                                                                                                                          :qid
                                                                                                                                                           @query.52)))
                                                                                                                                                       :qid
                                                                                                                                                        @query.51))))
                                                                                                                                                   :qid
                                                                                                                                                    @query.50)))
                                                                                                                                                :qid
                                                                                                                                                 @query.49))))
                                                                                                                                            :qid
                                                                                                                                             @query.48))))
                                                                                                                                        :qid
                                                                                                                                         @query.47))))
                                                                                                                                    :qid
                                                                                                                                     @query.46))))
                                                                                                                                :qid
                                                                                                                                 @query.45)))
                                                                                                                             :qid
                                                                                                                              @query.44)))
                                                                                                                          :qid
                                                                                                                           @query.43)))
                                                                                                                       :qid
                                                                                                                        @query.42)))
                                                                                                                    :qid
                                                                                                                     @query.41))))
                                                                                                                :qid
                                                                                                                 @query.40)))
                                                                                                             :qid
                                                                                                              @query.39))))
                                                                                                         :qid
                                                                                                          @query.38))))
                                                                                                     :qid
                                                                                                      @query.37))))
                                                                                                 :qid
                                                                                                  @query.36)))
                                                                                              :qid
                                                                                               @query.35)))
                                                                                           :qid
                                                                                            @query.34))))
                                                                                       :qid
                                                                                        @query.33)))
                                                                                    :qid @query.32))))
                                                                                :qid @query.31))))
                                                                            :qid @query.30)))
                                                                         :qid @query.29))))
                                                                     :qid @query.28))))
                                                                 :qid @query.27)))
                                                              :qid @query.26))))
                                                          :qid @query.25)))
                                                       :qid @query.24))))
                                                   :qid @query.23)))
                                                :qid @query.22)))
                                             :qid @query.21)))
                                          :qid @query.20))))
                                      :qid @query.19)))
                                   :qid @query.18))))
                               :qid @query.17)))
                            :qid @query.16))))
                        :qid @query.15)))
                     :qid @query.14))))
                 :qid @query.13))))
             :qid @query.12))))
         :qid @query.10))))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (FStar.UInt128.add_u64_shift_left, 1)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (k: Prims.pos).
;   (forall (_: Prims.squash (a < k)). (* - Could not prove post-condition *) k > 0 ==> k <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       a < k /\ (forall (pure_result: Prims.unit). (a + b * k) / k == b ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (a + b * k) / k = a / k + b ==>
;           (k > 0 ==> k <> 0) /\
;           (forall (any_result: Prims.pos).
;               k == any_result ==>
;               a < k /\ (forall (pure_result: Prims.unit). a / k = 0 ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_plus_multiple’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(573,2-574,33); use=FStar.UInt128.fst(573,2-574,33)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.squash (Prims.b2t (Prims.op_LessThan @x0 @x2))))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(573,2-574,33)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(572,32-572,33)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(573,2-574,33)
           (not (= @x2 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.UInt128.fst(571,18-571,25); use=FStar.UInt128.fst(573,2-574,33)
           (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x2))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(573,2-574,33)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(572,17-572,39); use=FStar.UInt128.fst(573,2-574,33)
               (or
                label_3
                ;; def=FStar.UInt128.fst(572,17-572,39); use=FStar.UInt128.fst(573,2-574,33)
                (= (Prims.op_Division (Prims.op_Addition @x0 (Prims.op_Star @x1 @x2)) @x2) @x1)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(573,2-574,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(573,2-574,33)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(573,2-574,33)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(573,2-574,33)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(573,7-573,30)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(312,8-312,39); use=FStar.UInt128.fst(573,7-573,30)
              (=
               (Prims.op_Division (Prims.op_Addition @x0 (Prims.op_Star @x1 @x2)) @x2)
               (Prims.op_Addition (Prims.op_Division @x0 @x2) @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(573,2-574,33)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(574,32-574,33)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(574,32-574,33)
               (or
                label_4
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(574,32-574,33)
                (not (= @x2 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(573,2-574,33)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=FStar.Math.Lemmas.fsti(278,37-278,38); use=FStar.UInt128.fst(573,2-574,33)
                  (= @x2 @x5))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(574,7-574,29)
                 (and
                  ;; def=FStar.Math.Lemmas.fsti(279,18-279,23); use=FStar.UInt128.fst(574,7-574,29)
                  (or
                   label_5
                   ;; def=FStar.Math.Lemmas.fsti(279,18-279,23); use=FStar.UInt128.fst(574,7-574,29)
                   (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x2)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(574,7-574,29)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(279,34-279,43); use=FStar.UInt128.fst(574,7-574,29)
                      (= (Prims.op_Division @x0 @x2) (BoxInt 0)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(574,7-574,29)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(574,7-574,29)
                      (ApplyTT @x3 @x6)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.4)))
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

; QUERY ID: (FStar.UInt128.div_plus_multiple, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k1: Prims.pos) (k2: Prims.pos) (_: Prims.squash (n < k1)).
;   (* - Could not prove post-condition *)
;   k1 * k2 <> 0 /\
;   (forall (return_val: Prims.nonzero).
;       return_val == k1 * k2 ==>
;       (forall (any_result: Prims.int). k1 * m / (k1 * k2) == any_result ==> k1 * k2 <> 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.div_add_small’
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
   ;; def=FStar.UInt128.fst(576,0-578,58); use=FStar.UInt128.fst(576,0-578,58)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos)
       (HasType @x4 (Prims.squash (Prims.b2t (Prims.op_LessThan @x0 @x2)))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(578,17-578,57)
      (and
       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(578,25-578,32)
       (or
        label_1
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(578,25-578,32)
        (not (= (Prims.op_Star @x2 @x3) (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(578,17-578,57)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(578,17-578,57)
           (= @x5 (Prims.op_Star @x2 @x3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(578,17-578,57)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.int)
              ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(578,17-578,57)
              (= (Prims.op_Division (Prims.op_Star @x2 @x1) (Prims.op_Star @x2 @x3)) @x6))
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(578,49-578,56)
             (or
              label_2
              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(578,49-578,56)
              (not (= (Prims.op_Star @x2 @x3) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.div_add_small, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k1: Prims.pos) (k2: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     n < k1 /\
;     (forall (pure_result: Prims.unit).
;         k1 * m / (k1 * k2) == (n + k1 * m) / (k1 * k2) ==> p pure_result) ==>
;     k1 * m >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == k1 * m ==>
;         (k1 > 0 ==> k1 >= 0 /\ k1 > 0) /\
;         (forall (any_result: Prims.pos).
;             k1 == any_result ==>
;             (k2 > 0 ==> k2 >= 0 /\ k2 > 0) /\
;             (forall (any_result: Prims.pos).
;                 k2 == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     k1 * m / (k1 * k2) == k1 * m / k1 / k2 ==>
;                     n + k1 * m >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == n + k1 * m ==>
;                         (k1 > 0 ==> k1 >= 0 /\ k1 > 0) /\
;                         (forall (any_result: Prims.pos).
;                             k1 == any_result ==>
;                             (k2 > 0 ==> k2 >= 0 /\ k2 > 0) /\
;                             (forall (any_result: Prims.pos).
;                                 k2 == any_result ==>
;                                 (forall (pure_result: Prims.unit).
;                                     (n + k1 * m) / (k1 * k2) == (n + k1 * m) / k1 / k2 ==>
;                                     (k1 > 0 ==> k1 >= 0 /\ k1 > 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         k1 == any_result ==>
;                                         (forall (pure_result: Prims.unit).
;                                             m * k1 / k1 == m ==>
;                                             (k1 > 0 ==> k1 <> 0) /\
;                                             (forall (any_result: Prims.pos).
;                                                 k1 == any_result ==>
;                                                 (forall (any_result: Prims.int).
;                                                     k1 * m / k1 == any_result ==>
;                                                     (forall (any_result: Prims.prop).
;                                                         k1 * m / k1 == m == any_result ==>
;                                                         k1 * m / k1 == m /\
;                                                         (forall (pure_result: Prims.unit).
;                                                             k1 * m / k1 == m ==>
;                                                             n < k1 /\
;                                                             (forall (pure_result: Prims.unit).
;                                                                 (n + m * k1) / k1 == m ==>
;                                                                 p pure_result)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_add_small’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt128.fst(577,18-577,26); use=FStar.UInt128.fst(580,2-584,26)
          (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(580,2-584,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt128.fst(578,17-578,57); use=FStar.UInt128.fst(580,2-584,26)
              (or
               label_2
               ;; def=FStar.UInt128.fst(578,17-578,57); use=FStar.UInt128.fst(580,2-584,26)
               (=
                (Prims.op_Division (Prims.op_Star @x2 @x1) (Prims.op_Star @x2 @x3))
                (Prims.op_Division
                 (Prims.op_Addition @x0 (Prims.op_Star @x2 @x1))
                 (Prims.op_Star @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(580,2-584,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(580,2-584,26)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(580,2-584,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(580,2-584,26)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,14-580,20)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,14-580,20)
           (>= (BoxInt_proj_0 (Prims.op_Star @x2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(580,2-584,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(580,2-584,26)
              (= @x5 (Prims.op_Star @x2 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(580,21-580,23)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(580,21-580,23)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,21-580,23)
                (or
                 label_4
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,21-580,23)
                 (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(580,21-580,23)
                (or
                 label_5
                 ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(580,21-580,23)
                 (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.pos)
                  ;; def=FStar.UInt128.fst(211,27-579,24); use=FStar.UInt128.fst(580,2-584,26)
                  (= @x2 @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(580,24-580,26)
                   (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(580,24-580,26)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,24-580,26)
                    (or
                     label_6
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(580,24-580,26)
                     (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(580,24-580,26)
                    (or
                     label_7
                     ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(580,24-580,26)
                     (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.pos)
                      ;; def=FStar.UInt128.fst(211,43-579,27); use=FStar.UInt128.fst(580,2-584,26)
                      (= @x3 @x7))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(580,2-580,13)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.unit)
                         ;; def=FStar.UInt128.fst(212,8-212,38); use=FStar.UInt128.fst(580,2-580,13)
                         (=
                          (Prims.op_Division (Prims.op_Star @x2 @x1) (Prims.op_Star @x2 @x3))
                          (Prims.op_Division (Prims.op_Division (Prims.op_Star @x2 @x1) @x2) @x3)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,14-581,22)
                         (or
                          label_8
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,14-581,22)
                          (>=
                           (BoxInt_proj_0 (Prims.op_Addition @x0 (Prims.op_Star @x2 @x1)))
                           (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(580,2-584,26)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.nat)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(580,2-584,26)
                             (= @x9 (Prims.op_Addition @x0 (Prims.op_Star @x2 @x1))))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(581,23-581,25)
                              (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(581,23-581,25)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,23-581,25)
                               (or
                                label_9
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,23-581,25)
                                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(581,23-581,25)
                               (or
                                label_10
                                ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(581,23-581,25)
                                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.pos)
                                 ;; def=FStar.UInt128.fst(211,27-579,24); use=FStar.UInt128.fst(580,2-584,26)
                                 (= @x2 @x10))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                                (and
                                 (implies
                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(581,26-581,28)
                                  (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                                  ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(581,26-581,28)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,26-581,28)
                                   (or
                                    label_11
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(581,26-581,28)
                                    (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(581,26-581,28)
                                   (or
                                    label_12
                                    ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(581,26-581,28)
                                    (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.pos)
                                     ;; def=FStar.UInt128.fst(211,43-579,27); use=FStar.UInt128.fst(580,2-584,26)
                                     (= @x3 @x11))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(581,2-581,13)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.unit)
                                        ;; def=FStar.UInt128.fst(212,8-212,38); use=FStar.UInt128.fst(581,2-581,13)
                                        (=
                                         (Prims.op_Division
                                          (Prims.op_Addition @x0 (Prims.op_Star @x2 @x1))
                                          (Prims.op_Star @x2 @x3))
                                         (Prims.op_Division
                                          (Prims.op_Division
                                           (Prims.op_Addition @x0 (Prims.op_Star @x2 @x1))
                                           @x2)
                                          @x3)))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                                       (and
                                        (implies
                                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(582,19-582,21)
                                         (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                         ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(582,19-582,21)
                                         (and
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(582,19-582,21)
                                          (or
                                           label_13
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(582,19-582,21)
                                           (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                          ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(582,19-582,21)
                                          (or
                                           label_14
                                           ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(582,19-582,21)
                                           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Prims.pos)
                                            ;; def=FStar.UInt128.fst(216,30-579,24); use=FStar.UInt128.fst(580,2-584,26)
                                            (= @x2 @x13))
                                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(582,2-582,16)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.unit)
                                               ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(582,2-582,16)
                                               (=
                                                (Prims.op_Division (Prims.op_Star @x1 @x2) @x2)
                                                @x1))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(580,2-584,26)
                                              (and
                                               (implies
                                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(583,15-583,17)
                                                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(583,15-583,17)
                                                (or
                                                 label_15
                                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(583,15-583,17)
                                                 (not (= @x2 (BoxInt 0)))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.pos)
                                                   ;; def=FStar.UInt128.fst(580,2-584,26); use=FStar.UInt128.fst(580,2-584,26)
                                                   (= @x2 @x15))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.int)
                                                      ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(580,2-584,26)
                                                      (=
                                                       (Prims.op_Division
                                                        (Prims.op_Star @x2 @x1)
                                                        @x2)
                                                       @x16))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(580,2-584,26)
                                                     (forall ((@x17 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x17 Prims.prop)
                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(580,2-584,26)
                                                         (=
                                                          (Prims.eq2
                                                           U_zero
                                                           Prims.int
                                                           (Prims.op_Division
                                                            (Prims.op_Star @x2 @x1)
                                                            @x2)
                                                           @x1)
                                                          @x17))
                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(583,2-583,8)
                                                        (and
                                                         ;; def=FStar.UInt128.fst(583,9-583,23); use=FStar.UInt128.fst(583,2-583,8)
                                                         (or
                                                          label_16
                                                          ;; def=FStar.UInt128.fst(583,9-583,23); use=FStar.UInt128.fst(583,2-583,8)
                                                          (=
                                                           (Prims.op_Division
                                                            (Prims.op_Star @x2 @x1)
                                                            @x2)
                                                           @x1))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(583,2-583,8)
                                                         (forall ((@x18 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x18 Prims.unit)
                                                             ;; def=FStar.UInt128.fst(583,9-583,23); use=FStar.UInt128.fst(583,2-583,8)
                                                             (=
                                                              (Prims.op_Division
                                                               (Prims.op_Star @x2 @x1)
                                                               @x2)
                                                              @x1))
                                                            ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(584,2-584,19)
                                                            (and
                                                             ;; def=FStar.UInt128.fst(571,18-571,25); use=FStar.UInt128.fst(584,2-584,19)
                                                             (or
                                                              label_17
                                                              ;; def=FStar.UInt128.fst(571,18-571,25); use=FStar.UInt128.fst(584,2-584,19)
                                                              (<
                                                               (BoxInt_proj_0 @x0)
                                                               (BoxInt_proj_0 @x2)))
                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(584,2-584,19)
                                                             (forall ((@x19 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x19 Prims.unit)
                                                                 ;; def=FStar.UInt128.fst(572,17-572,39); use=FStar.UInt128.fst(584,2-584,19)
                                                                 (=
                                                                  (Prims.op_Division
                                                                   (Prims.op_Addition
                                                                    @x0
                                                                    (Prims.op_Star @x1 @x2))
                                                                   @x2)
                                                                  @x1))
                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(584,2-584,19)
                                                                (Valid
                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(584,2-584,19)
                                                                 (ApplyTT @x4 @x19)))
                                                               :qid @query.17))))
                                                           :qid @query.16))))
                                                       :qid @query.15)))
                                                    :qid @query.14)))
                                                 :qid @query.13))))
                                             :qid @query.12)))
                                          :qid @query.11))))
                                      :qid @query.10)))
                                   :qid @query.9))))
                               :qid @query.8))))
                           :qid @query.7))))
                       :qid @query.6)))
                    :qid @query.5))))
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

; QUERY ID: (FStar.UInt128.div_add_small, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k1: Prims.pos) (k2: Prims.pos) (_: Prims.squash (n < k1)).
;   (* - Could not prove post-condition *)
;   k1 * k2 <> 0 /\
;   (forall (return_val: Prims.nonzero).
;       return_val == k1 * k2 ==>
;       (forall (any_result: Prims.int).
;           k1 * m % (k1 * k2) == any_result ==>
;           (forall (any_result: Prims.int). n + k1 * m % (k1 * k2) == any_result ==> k1 * k2 <> 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.add_mod_small’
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
   ;; def=FStar.UInt128.fst(586,0-589,44); use=FStar.UInt128.fst(586,0-589,44)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos)
       (HasType @x4 (Prims.squash (Prims.b2t (Prims.op_LessThan @x0 @x2)))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(588,17-589,43)
      (and
       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(588,33-588,42)
       (or
        label_1
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(588,33-588,42)
        (not (= (Prims.op_Star @x2 @x3) (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(588,17-589,43)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(588,17-589,43)
           (= @x5 (Prims.op_Star @x2 @x3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(588,17-589,43)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.int)
              ;; def=FStar.UInt128.fst(588,17-589,43); use=FStar.UInt128.fst(588,17-589,43)
              (= (Prims.op_Modulus (Prims.op_Star @x2 @x1) (Prims.op_Star @x2 @x3)) @x6))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(588,17-589,43)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Prims.int)
                 ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(588,17-589,43)
                 (=
                  (Prims.op_Addition
                   @x0
                   (Prims.op_Modulus (Prims.op_Star @x2 @x1) (Prims.op_Star @x2 @x3)))
                  @x7))
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(589,33-589,42)
                (or
                 label_2
                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(589,33-589,42)
                 (not (= (Prims.op_Star @x2 @x3) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.add_mod_small, 1)
; STATUS: unsat
