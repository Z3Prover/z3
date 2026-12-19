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

(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Array.Core.array (Universe Term) Term)
(declare-fun Pulse.Lib.Array.Core.length (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Vec.vec (Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for Pulse.Lib.Vec.vec
;;; Fact-ids: Name Pulse.Lib.Vec.vec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(26,5-26,8); use=Pulse.Lib.Vec.fst(26,5-26,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Vec.vec @x0) (Pulse.Lib.Array.Core.array U_zero @x0))
    :pattern ((Pulse.Lib.Vec.vec @x0))
    :qid equation_Pulse.Lib.Vec.vec))
  :named equation_Pulse.Lib.Vec.vec))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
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
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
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
; Lemma: FStar.SizeT.fits_at_least_16
;;; Fact-ids: Name FStar.SizeT.fits_at_least_16; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fsti(23,14-23,20)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fsti(23,24-23,35)
      (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 16)))))
     ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
     (Valid
      ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_at_least_16))
  :named lemma_FStar.SizeT.fits_at_least_16))
; Lemma: FStar.SizeT.fits_lte
;;; Fact-ids: Name FStar.SizeT.fits_lte; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fsti(109,13-109,19)
      (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
      ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
      (Valid
       ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
       (FStar.SizeT.fits @x1)))
     ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
     (Valid
      ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0) (FStar.SizeT.fits @x1))
    :qid lemma_FStar.SizeT.fits_lte))
  :named lemma_FStar.SizeT.fits_lte))
; Lemma: FStar.SizeT.fits_nonneg
;;; Fact-ids: Name FStar.SizeT.fits_nonneg; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
      (Valid
       ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fsti(15,19-15,25)
     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_nonneg))
  :named lemma_FStar.SizeT.fits_nonneg))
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
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
  :named non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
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
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
  :named non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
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
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,20-28,23); use=FStar.SizeT.fsti(28,20-28,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
      (Valid
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :qid refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
  :named refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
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
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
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
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(11,4-11,8); use=FStar.SizeT.fsti(11,4-11,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.Core.array; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(33,4-33,9); use=Pulse.Lib.Array.Core.fsti(33,4-33,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Array.Core.array @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Array.Core.array @u0 @x1))
    :qid typing_Pulse.Lib.Array.Core.array))
  :named typing_Pulse.Lib.Array.Core.array))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.Core.length; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(35,4-35,10); use=Pulse.Lib.Array.Core.fsti(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1)))
     (HasType (Pulse.Lib.Array.Core.length @u0 @x1 @x2) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((Pulse.Lib.Array.Core.length @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Array.Core.length))
  :named typing_Pulse.Lib.Array.Core.length))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Vec.vec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(26,5-26,8); use=Pulse.Lib.Vec.fst(26,5-26,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Vec.vec @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Vec.vec @x0))
    :qid typing_Pulse.Lib.Vec.vec))
  :named typing_Pulse.Lib.Vec.vec))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (v: Pulse.Lib.Vec.vec a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.nat).
;     (forall (ghost_result: Prims.nat). FStar.SizeT.fits ghost_result ==> p ghost_result) ==>
;     (forall (ghost_result: Prims.nat).
;         FStar.SizeT.fits ghost_result ==>
;         ghost_result == Pulse.Lib.Array.Core.length v ==>
;         (forall (return_val: Prims.nat). return_val == ghost_result ==> p return_val))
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
      (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Vec.vec @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.nat))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Vec.fst(27,15-27,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.nat))
              ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Vec.fst(27,15-27,25)
              (or
               label_2
               ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Vec.fst(27,15-27,25)
               (Valid
                ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Vec.fst(27,15-27,25)
                (FStar.SizeT.fits @x3))))
             ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Vec.fst(27,15-27,25)
             (Valid
              ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Vec.fst(27,15-27,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Vec.fst(27,15-27,25)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Vec.fst(27,15-27,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Vec.fst(27,15-27,25)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.nat)
             ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Vec.fst(27,15-27,25)
             (Valid
              ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Vec.fst(27,15-27,25)
              (FStar.SizeT.fits @x3))
             ;; def=Pulse.Lib.Vec.fst(27,15-27,25); use=Pulse.Lib.Vec.fst(27,15-27,25)
             (= @x3 (Pulse.Lib.Array.Core.length U_zero @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                (= @x4 @x3))
               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
               (Valid
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (ApplyTT @x2 @x4)))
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

; QUERY ID: (Pulse.Lib.Vec.length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.pts_to@tok (Universe) Term)
(declare-fun Pulse.Lib.Vec.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Vec.pts_to@tok () Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; [@@@ mkey]v: vec a -> s: Seq.seq a -> slprop
(declare-fun Tm_arrow_19bb396b3a373d804ae0c0fc773ac166 () Term)
; [@@@ Pulse.Lib.Core.mkey]x: Pulse.Lib.Array.Core.array a -> s: FStar.Seq.Base.seq a   -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde (Universe) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_array; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_4f22893ec5577e2f4e2f1fafcbeb22a3))
  :named @kick_partial_app_4f22893ec5577e2f4e2f1fafcbeb22a3))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_larray; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_6f7aac62124990e164213420e69ee81d))
  :named @kick_partial_app_6f7aac62124990e164213420e69ee81d))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Vec.has_pts_to_vec; Namespace Pulse.Lib.Vec
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Vec.pts_to@tok))
  :named @kick_partial_app_7587b6a20afe5301043b6ff77d1c3844))
; interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u1))
     (and
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm)
          (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.2))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.3))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u1)))
    :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
  :named Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
; interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(41,6-45,8); use=Pulse.Lib.Vec.fst(29,4-29,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_19bb396b3a373d804ae0c0fc773ac166)
     (and
      ;; def=Pulse.Lib.Vec.fsti(41,6-45,8); use=Pulse.Lib.Vec.fst(29,4-29,10)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.Lib.Vec.vec @x1))
          (HasType @x3 PulseCore.FractionalPermission.perm)
          (HasType @x4 (FStar.Seq.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Vec.fsti(41,6-45,8); use=Pulse.Lib.Vec.fst(29,4-29,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166.2))
      ;; def=Pulse.Lib.Vec.fsti(41,6-45,8); use=Pulse.Lib.Vec.fst(29,4-29,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Pulse.Lib.Vec.vec @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166.3))
      ;; def=Pulse.Lib.Vec.fsti(41,6-45,8); use=Pulse.Lib.Vec.fst(29,4-29,10)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.Lib.Vec.vec @x1))
          (HasType @x3 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_19bb396b3a373d804ae0c0fc773ac166))
    :qid Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166))
  :named Pulse.Lib.Vec_interpretation_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166))
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for Pulse.Lib.Vec.pts_to
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(29,4-29,10); use=Pulse.Lib.Vec.fst(29,4-29,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3)
     (Pulse.Lib.Array.PtsTo.pts_to U_zero @x0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Vec.pts_to))
  :named equation_Pulse.Lib.Vec.pts_to))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Array.PtsTo.pts_to@tok @u0)
     (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u0))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to@tok @u0))
    :qid function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
  :named function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(29,4-29,10); use=Pulse.Lib.Vec.fst(29,4-29,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Vec.pts_to@tok Tm_arrow_19bb396b3a373d804ae0c0fc773ac166))
     ;; def=Pulse.Lib.Vec.fst(29,4-29,10); use=Pulse.Lib.Vec.fst(29,4-29,10)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Vec.pts_to@tok @x1) @x2) @x3) @x4)
        (Pulse.Lib.Vec.pts_to @x1 @x2 @x3 @x4))
       :pattern ((Pulse.Lib.Vec.pts_to @x1 @x2 @x3 @x4))
       :qid function_token_typing_Pulse.Lib.Vec.pts_to.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Vec.pts_to@tok))
    :qid function_token_typing_Pulse.Lib.Vec.pts_to))
  :named function_token_typing_Pulse.Lib.Vec.pts_to))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; kinding_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! (HasType
   Tm_arrow_19bb396b3a373d804ae0c0fc773ac166
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_19bb396b3a373d804ae0c0fc773ac166))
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
; Lemma: Pulse.Lib.Array.PtsTo.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to_timeless; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36)
     (Valid
      ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Array.PtsTo.pts_to_timeless))
  :named lemma_Pulse.Lib.Array.PtsTo.pts_to_timeless))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4)
       (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Array.PtsTo.pts_to.1))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to@tok @u0))
    :qid token_correspondence_Pulse.Lib.Array.PtsTo.pts_to))
  :named token_correspondence_Pulse.Lib.Array.PtsTo.pts_to))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(29,4-29,10); use=Pulse.Lib.Vec.fst(29,4-29,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Vec.pts_to@tok @x0) @x1) @x2) @x3)
     (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Vec.pts_to@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_Pulse.Lib.Vec.pts_to))
  :named token_correspondence_Pulse.Lib.Vec.pts_to))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Array.PtsTo.pts_to))
  :named typing_Pulse.Lib.Array.PtsTo.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(29,4-29,10); use=Pulse.Lib.Vec.fst(29,4-29,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Vec.vec @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
     (HasType (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Vec.pts_to))
  :named typing_Pulse.Lib.Vec.pts_to))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (_: Pulse.Lib.Vec.vec a)
;   (_: PulseCore.FractionalPermission.perm)
;   (_: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Vec.pts_to _ _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_timeless’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fst(30,28-30,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Vec.fsti(53,10-53,36); use=Pulse.Lib.Vec.fst(30,28-30,30)
              (or
               label_2
               ;; def=Pulse.Lib.Vec.fsti(53,10-53,36); use=Pulse.Lib.Vec.fst(30,28-30,30)
               (Valid
                ;; def=Pulse.Lib.Vec.fsti(53,10-53,36); use=Pulse.Lib.Vec.fst(30,28-30,30)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Vec.fst(30,28-30,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Vec.fst(30,28-30,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Vec.fst(30,28-30,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Vec.fst(30,28-30,30)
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

; QUERY ID: (Pulse.Lib.Vec.pts_to_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.SizeT.t (Dummy_sort) Term)
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun FStar.SizeT.v (Term) Term)
(declare-fun Tm_refine_207024d2522be2ff59992eb07d6dc785 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.SizeT.t @u0)))
    :pattern ((FStar.SizeT.t @u0))
    :qid constructor_distinct_FStar.SizeT.t))
  :named constructor_distinct_FStar.SizeT.t))
; haseq for Tm_refine_207024d2522be2ff59992eb07d6dc785
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0))))
    :qid haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
  :named haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; Lemma: FStar.SizeT.size_uint_to_t_inj
;;; Fact-ids: Name FStar.SizeT.size_uint_to_t_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
      (Valid
       ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fsti(51,13-51,33)
     (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid lemma_FStar.SizeT.size_uint_to_t_inj))
  :named lemma_FStar.SizeT.size_uint_to_t_inj))
; Lemma: FStar.SizeT.size_v_inj
;;; Fact-ids: Name FStar.SizeT.size_v_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fsti(45,13-45,33)
     (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0))
    :pattern ((FStar.SizeT.v @x0))
    :qid lemma_FStar.SizeT.size_v_inj))
  :named lemma_FStar.SizeT.size_v_inj))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fsti(40,21-40,29)
      (= (FStar.SizeT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2)))
    :qid refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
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
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.t @u0) Prims.eqtype)
    :pattern ((FStar.SizeT.t @u0))
    :qid typing_FStar.SizeT.t))
  :named typing_FStar.SizeT.t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,4-38,13); use=FStar.SizeT.fsti(38,4-38,13)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
      (Valid
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
       (FStar.SizeT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.SizeT.uint_to_t @x0) (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid typing_FStar.SizeT.uint_to_t))
  :named typing_FStar.SizeT.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,4-28,5); use=FStar.SizeT.fsti(28,4-28,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     (HasType (FStar.SizeT.v @x0) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.v @x0))
    :qid typing_FStar.SizeT.v))
  :named typing_FStar.SizeT.v))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(75,40-75,41); use=Pulse.Lib.Vec.fsti(75,40-75,41)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (i: FStar.SizeT.t)
;   (p: PulseCore.FractionalPermission.perm)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(78,11-79,22): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(70,0-79,49): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(79,44-79,45)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(79,44-79,45)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(79,32-79,37)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(79,32-79,37)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(75,40-75,41); use=Pulse.Lib.Vec.fsti(75,40-75,41)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(75,2-75,57); use=Pulse.Lib.Vec.fsti(75,2-75,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (v: Pulse.Lib.Vec.vec a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (p: PulseCore.FractionalPermission.perm).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (s:
;           FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;           (x: a).
;           (* - Could not prove post-condition *)
;           forall (any_result: FStar.Seq.Base.seq a).
;             s == any_result ==>
;             (forall (pure_result: Prims.nat).
;                 FStar.SizeT.fits pure_result ==>
;                 FStar.SizeT.v i == pure_result ==> FStar.SizeT.v i < FStar.Seq.Base.length s)
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.op_Array_Access’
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
   ;; def=Pulse.Lib.Vec.fsti(70,0-79,49); use=Pulse.Lib.Vec.fsti(70,0-79,49)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(71,7-79,22); use=Pulse.Lib.Vec.fsti(71,7-79,22)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Vec.vec @x0))
         ;; def=Pulse.Lib.Vec.fsti(72,5-79,22); use=Pulse.Lib.Vec.fsti(72,5-79,22)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(73,5-79,22); use=Pulse.Lib.Vec.fsti(73,5-79,22)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 PulseCore.FractionalPermission.perm)
               ;; def=Pulse.Lib.Vec.fsti(74,6-79,22); use=Pulse.Lib.Vec.fsti(74,6-79,22)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                   (HasType @x5 @x0))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
                      ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                      (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4) @x6))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.nat)
                         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                         (Valid
                          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                          (FStar.SizeT.fits @x7))
                         ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                         (= (FStar.SizeT.v @x2) @x7))
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(79,40-79,48)
                        (or
                         label_1
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(78,11-79,22)
                         (<
                          (BoxInt_proj_0 (FStar.SizeT.v @x2))
                          (BoxInt_proj_0
                           (FStar.Seq.Base.length
                            U_zero
                            @x0
                            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
                       :qid @query.6)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.op_Array_Access, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(87,40-87,41); use=Pulse.Lib.Vec.fsti(87,40-87,41)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (i: FStar.SizeT.t)
;   (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: Prims.unit)
;   (s': FStar.Seq.Base.seq a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(89,19-89,71): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(82,0-89,71): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(89,64-89,65)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(89,64-89,65)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(89,54-89,57)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(89,54-89,57)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(87,40-87,41); use=Pulse.Lib.Vec.fsti(87,40-87,41)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(87,2-87,57); use=Pulse.Lib.Vec.fsti(87,2-87,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (v: Pulse.Lib.Vec.vec a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (x: a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (s:
;           FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;           (x: Prims.unit).
;           (* - Could not prove post-condition *)
;           forall (s': FStar.Seq.Base.seq a).
;             (* - Could not prove post-condition *)
;             forall (any_result: FStar.Seq.Base.seq a).
;               s == any_result ==>
;               (forall (pure_result: Prims.nat).
;                   FStar.SizeT.fits pure_result ==>
;                   FStar.SizeT.v i == pure_result ==> FStar.SizeT.v i < FStar.Seq.Base.length s)
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.op_Array_Assignment’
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
   ;; def=Pulse.Lib.Vec.fsti(82,0-89,71); use=Pulse.Lib.Vec.fsti(82,0-89,71)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(83,6-89,71); use=Pulse.Lib.Vec.fsti(83,6-89,71)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Vec.vec @x0))
         ;; def=Pulse.Lib.Vec.fsti(84,5-89,71); use=Pulse.Lib.Vec.fsti(84,5-89,71)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(85,5-89,71); use=Pulse.Lib.Vec.fsti(85,5-89,71)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.Vec.fsti(86,5-89,71); use=Pulse.Lib.Vec.fsti(86,5-89,71)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                   (HasType @x5 Prims.unit))
                  ;; def=Pulse.Lib.Vec.fsti(89,19-89,71); use=Pulse.Lib.Vec.fsti(89,19-89,71)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(89,23-89,71)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
                         ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=Pulse.Lib.Vec.fsti(89,23-89,71)
                         (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4) @x7))
                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(89,64-89,65)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nat)
                            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(89,64-89,65)
                            (Valid
                             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(89,64-89,65)
                             (FStar.SizeT.fits @x8))
                            ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(89,54-89,68)
                            (= (FStar.SizeT.v @x2) @x8))
                           ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(89,60-89,68)
                           (or
                            label_1
                            ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(89,60-89,68)
                            (<
                             (BoxInt_proj_0 (FStar.SizeT.v @x2))
                             (BoxInt_proj_0
                              (FStar.Seq.Base.length
                               U_zero
                               @x0
                               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
                          :qid @query.7)))
                       :qid @query.6)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.op_Array_Assignment, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxReal_proj_0 @x1) 0))
     (= (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal (/ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Slash_Dot))
  :named primitive_FStar.Real.op_Slash_Dot))
; refinement_interpretation
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Real.fsti(39,21-39,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
      (not
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
       (= @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
    :qid refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
  :named refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
     (HasType (FStar.Real.op_Slash_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Slash_Dot))
  :named typing_FStar.Real.op_Slash_Dot))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(104,10-105,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(97,0-105,33): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Vec.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Vec.pts_to_timeless; Namespace Pulse.Lib.Vec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Vec.vec @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
     ;; def=Pulse.Lib.Vec.fsti(53,10-53,36); use=Pulse.Lib.Vec.fst(30,4-30,19)
     (Valid
      ;; def=Pulse.Lib.Vec.fsti(53,10-53,36); use=Pulse.Lib.Vec.fst(30,4-30,19)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Vec.pts_to @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Vec.pts_to_timeless))
  :named lemma_Pulse.Lib.Vec.pts_to_timeless))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: Pulse.Lib.Vec.vec a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (s: FStar.Ghost.erased (FStar.Seq.Base.seq a)).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (p: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         p /. 2.0R >. 0.0R /\
;         (forall (return_val: PulseCore.FractionalPermission.perm).
;             return_val == p /. 2.0R ==>
;             (forall (any_result: Pulse.Lib.Core.slprop).
;                 Pulse.Lib.Vec.pts_to v s == any_result ==> p /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.share’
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
   ;; def=Pulse.Lib.Vec.fsti(97,0-105,33); use=Pulse.Lib.Vec.fsti(97,0-105,33)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(99,6-105,16); use=Pulse.Lib.Vec.fsti(99,6-105,16)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Vec.vec @x0))
         ;; def=Pulse.Lib.Vec.fsti(100,5-105,16); use=Pulse.Lib.Vec.fsti(100,5-105,16)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
            ;; def=Pulse.Lib.Vec.fsti(101,6-105,16); use=Pulse.Lib.Vec.fsti(101,6-105,16)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 PulseCore.FractionalPermission.perm) (HasType @x4 Prims.unit))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Vec.fsti(104,10-105,16)
               (and
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(104,23-104,25)
                (or
                 label_1
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(104,23-104,25)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(104,23-104,25)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                   (BoxReal 0.0))))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 PulseCore.FractionalPermission.perm)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                    (= @x5 (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Pulse.Lib.Core.slprop)
                       ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                       (=
                        (Pulse.Lib.Vec.pts_to
                         @x0
                         @x1
                         (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x2))
                        @x6))
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(105,23-105,25)
                      (or
                       label_2
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                       (Valid
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(104,10-105,16)
                        (FStar.Real.op_Greater_Dot
                         (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                         (BoxReal 0.0)))))
                     :qid @query.5)))
                  :qid @query.4))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Plus_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Plus_Dot))
  :named typing_FStar.Real.op_Plus_Dot))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (s0: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (s1: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(116,10-117,25): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(108,0-117,25): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: Pulse.Lib.Vec.vec a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (s0: FStar.Ghost.erased (FStar.Seq.Base.seq a)).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (s1: FStar.Ghost.erased (FStar.Seq.Base.seq a)).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (p0: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (p1: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;             (* - Could not prove post-condition *) p0 +. p1 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.gather’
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
   ;; def=Pulse.Lib.Vec.fsti(108,0-117,25); use=Pulse.Lib.Vec.fsti(108,0-117,25)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(110,6-117,25); use=Pulse.Lib.Vec.fsti(110,6-117,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Vec.vec @x0))
         ;; def=Pulse.Lib.Vec.fsti(111,5-117,25); use=Pulse.Lib.Vec.fsti(111,5-117,25)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
            ;; def=Pulse.Lib.Vec.fsti(112,11-117,25); use=Pulse.Lib.Vec.fsti(112,11-117,25)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
               ;; def=Pulse.Lib.Vec.fsti(112,11-117,25); use=Pulse.Lib.Vec.fsti(112,11-117,25)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.Vec.fsti(113,11-117,25); use=Pulse.Lib.Vec.fsti(113,11-117,25)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x5 PulseCore.FractionalPermission.perm) (HasType @x6 Prims.unit))
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(116,24-116,26)
                     (or
                      label_1
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(116,24-116,26)
                      (Valid
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Vec.fsti(116,24-116,26)
                       (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Vec.length (Term Term) Term)
; Equation for Pulse.Lib.Vec.length
;;; Fact-ids: Name Pulse.Lib.Vec.length; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(27,4-27,10); use=Pulse.Lib.Vec.fst(27,4-27,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Vec.length @x0 @x1) (Pulse.Lib.Array.Core.length U_zero @x0 @x1))
    :pattern ((Pulse.Lib.Vec.length @x0 @x1))
    :qid equation_Pulse.Lib.Vec.length))
  :named equation_Pulse.Lib.Vec.length))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Vec.length; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fst(27,4-27,10); use=Pulse.Lib.Vec.fst(27,4-27,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Vec.vec @x0)))
     (HasType (Pulse.Lib.Vec.length @x0 @x1) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((Pulse.Lib.Vec.length @x0 @x1))
    :qid typing_Pulse.Lib.Vec.length))
  :named typing_Pulse.Lib.Vec.length))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (v: Pulse.Lib.Vec.vec a).
;   (* - Could not prove post-condition *) Pulse.Lib.Array.Core.length v == Pulse.Lib.Vec.length v
; Context: While encoding a query
; While typechecking the top-level declaration ‘let vec_to_array’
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
      (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Vec.vec @x0)))
      ;; def=Pulse.Lib.Vec.fsti(119,56-119,80); use=Pulse.Lib.Vec.fst(48,21-48,22)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fsti(119,56-119,80); use=Pulse.Lib.Vec.fst(48,21-48,22)
       (= (Pulse.Lib.Array.Core.length U_zero @x0 @x1) (Pulse.Lib.Vec.length @x0 @x1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.vec_to_array, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(28,4-28,7); use=Pulse.Lib.Reference.fsti(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Reference.ref @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Reference.ref @u0 @x1))
    :qid typing_Pulse.Lib.Reference.ref))
  :named typing_Pulse.Lib.Reference.ref))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(134,34-134,35); use=Pulse.Lib.Vec.fsti(134,34-134,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(135,12-138,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(131,0-138,44): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(138,39-138,40)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(138,39-138,40)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(138,27-138,32)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(138,27-138,32)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(134,34-134,35); use=Pulse.Lib.Vec.fsti(134,34-134,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(134,2-134,50); use=Pulse.Lib.Vec.fsti(134,2-134,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a)).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (s:
;           FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;           (x: a).
;           (* - Could not prove post-condition *)
;           forall (any_result: FStar.Seq.Base.seq a).
;             s == any_result ==>
;             (forall (pure_result: Prims.nat).
;                 FStar.SizeT.fits pure_result ==>
;                 FStar.SizeT.v i == pure_result ==> FStar.SizeT.v i < FStar.Seq.Base.length s)
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.read_ref’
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
   ;; def=Pulse.Lib.Vec.fsti(131,0-138,44); use=Pulse.Lib.Vec.fsti(131,0-138,44)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(131,16-138,44); use=Pulse.Lib.Vec.fsti(131,16-138,44)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
         ;; def=Pulse.Lib.Vec.fsti(131,26-138,44); use=Pulse.Lib.Vec.fsti(131,26-138,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(132,5-138,44); use=Pulse.Lib.Vec.fsti(132,5-138,44)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
               ;; def=Pulse.Lib.Vec.fsti(133,6-138,44); use=Pulse.Lib.Vec.fsti(133,6-138,44)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                   (HasType @x5 @x0))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(135,12-138,44)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
                      ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=Pulse.Lib.Vec.fsti(135,12-138,44)
                      (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4) @x6))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(138,39-138,40)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.nat)
                         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(138,39-138,40)
                         (Valid
                          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(138,39-138,40)
                          (FStar.SizeT.fits @x7))
                         ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Vec.fsti(138,27-138,43)
                         (= (FStar.SizeT.v @x2) @x7))
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(138,35-138,43)
                        (or
                         label_1
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(138,35-138,43)
                         (<
                          (BoxInt_proj_0 (FStar.SizeT.v @x2))
                          (BoxInt_proj_0
                           (FStar.Seq.Base.length
                            U_zero
                            @x0
                            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
                       :qid @query.6)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.read_ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(71,37-71,38); use=Pulse.Lib.Vec.fst(71,37-71,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(72,12-75,42): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fst(76,1-83,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.read_ref] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(75,37-75,38)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(75,37-75,38)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fst(75,25-75,30)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fst(75,25-75,30)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.read_ref, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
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
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.rewrites_to_p))
  :named typing_Pulse.Lib.Core.rewrites_to_p))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(71,37-71,38); use=Pulse.Lib.Vec.fst(71,37-71,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)).
;   v == vc
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.read_ref] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3)))))
      ;; def=Pulse.Lib.Vec.fst(78,18-79,20); use=Pulse.Lib.Vec.fst(78,18-79,20)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(78,18-79,20); use=Pulse.Lib.Vec.fst(78,18-79,20)
       (= (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3) @x5)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.read_ref, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(71,37-71,38); use=Pulse.Lib.Vec.fst(71,37-71,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x (FStar.Seq.Base.index s (FStar.SizeT.v i)))).
;   vc == v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.read_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3))))
       (HasType @x7 Prims.unit)
       (HasType @x8 @x0)
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x8
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2))))))
      ;; def=Pulse.Lib.Vec.fst(81,18-82,28); use=Pulse.Lib.Vec.fst(81,18-82,28)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(81,18-82,28); use=Pulse.Lib.Vec.fst(81,18-82,28)
       (= @x5 (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.read_ref, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(71,37-71,38); use=Pulse.Lib.Vec.fst(71,37-71,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Vec.fst(83,2-83,3): check_return
; @Pulse.Lib.Vec.fst(83,2-83,3): Tm_Return
; @Pulse.Lib.Vec.fst(81,2-82,31): check_bind
; @Pulse.Lib.Vec.fst(81,2-82,31): Tm_Bind
; @Pulse.Lib.Vec.fst(81,2-82,31): check_assert
; @Pulse.Lib.Vec.fst(81,2-82,31): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(79,24-83,3): check_bind
; @Pulse.Lib.Vec.fst(79,24-83,3): Tm_Bind
; @Pulse.Lib.Vec.fst(79,24-83,3): check_tot_bind
; @Pulse.Lib.Vec.fst(79,24-83,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(78,2-79,23): check_bind
; @Pulse.Lib.Vec.fst(78,2-79,23): Tm_Bind
; @Pulse.Lib.Vec.fst(78,2-79,23): check_assert
; @Pulse.Lib.Vec.fst(78,2-79,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(76,1-83,3): check_bind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_Bind
; @Pulse.Lib.Vec.fst(76,1-83,3): check_tot_bind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.read_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3))))
       (HasType @x7 Prims.unit)
       (HasType @x8 @x0)
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x8
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2)))))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(75,37-75,38)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(75,37-75,38)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fst(75,25-75,30)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fst(75,25-75,30)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.read_ref, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(71,37-71,38); use=Pulse.Lib.Vec.fst(71,37-71,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,6-71,54); use=Pulse.Lib.Vec.fst(71,6-71,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
      (=
       @x2
       (FStar.Seq.Base.index
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; haseq for Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (__: a) (__: Prims.squash (__ == FStar.Seq.Base.index s (FStar.SizeT.v i))).
;   __ == FStar.Seq.Base.index s (FStar.SizeT.v i)
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(83,2-83,3): check_return
; @Pulse.Lib.Vec.fst(83,2-83,3): Tm_Return
; @Pulse.Lib.Vec.fst(81,2-82,31): check_bind
; @Pulse.Lib.Vec.fst(81,2-82,31): Tm_Bind
; @Pulse.Lib.Vec.fst(81,2-82,31): check_assert
; @Pulse.Lib.Vec.fst(81,2-82,31): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(79,24-83,3): check_bind
; @Pulse.Lib.Vec.fst(79,24-83,3): Tm_Bind
; @Pulse.Lib.Vec.fst(79,24-83,3): check_tot_bind
; @Pulse.Lib.Vec.fst(79,24-83,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(78,2-79,23): check_bind
; @Pulse.Lib.Vec.fst(78,2-79,23): Tm_Bind
; @Pulse.Lib.Vec.fst(78,2-79,23): check_assert
; @Pulse.Lib.Vec.fst(78,2-79,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(76,1-83,3): check_bind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_Bind
; @Pulse.Lib.Vec.fst(76,1-83,3): check_tot_bind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(76,1-83,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.read_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x3))))
       (HasType @x7 Prims.unit)
       (HasType @x8 @x0)
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x8
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2)))))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       (HasType @x12 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x11 @x0 @x4 @x2)))
      ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(71,25-75,40); use=Pulse.Lib.Vec.fst(71,21-75,40)
       (=
        @x11
        (FStar.Seq.Base.index
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
         (FStar.SizeT.v @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.read_ref, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(144,34-144,35); use=Pulse.Lib.Vec.fsti(144,34-144,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(145,12-147,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(140,0-147,41): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(147,34-147,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(147,34-147,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(147,24-147,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(147,24-147,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(144,34-144,35); use=Pulse.Lib.Vec.fsti(144,34-144,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(144,2-144,50); use=Pulse.Lib.Vec.fsti(144,2-144,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (x: a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a)).
;           (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;           forall (s:
;             FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;             (x: Prims.unit).
;             (* - Could not prove post-condition *)
;             forall (any_result: Pulse.Lib.Vec.vec a).
;               v == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   s == any_result ==>
;                   (forall (pure_result: Prims.nat).
;                       FStar.SizeT.fits pure_result ==>
;                       FStar.SizeT.v i == pure_result ==> FStar.SizeT.v i < FStar.Seq.Base.length s))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.write_ref’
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
   ;; def=Pulse.Lib.Vec.fsti(140,0-147,41); use=Pulse.Lib.Vec.fsti(140,0-147,41)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(140,17-147,41); use=Pulse.Lib.Vec.fsti(140,17-147,41)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
         ;; def=Pulse.Lib.Vec.fsti(140,27-147,41); use=Pulse.Lib.Vec.fsti(140,27-147,41)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(141,5-147,41); use=Pulse.Lib.Vec.fsti(141,5-147,41)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.Vec.fsti(142,5-147,41); use=Pulse.Lib.Vec.fsti(142,5-147,41)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
                  ;; def=Pulse.Lib.Vec.fsti(143,6-147,41); use=Pulse.Lib.Vec.fsti(143,6-147,41)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and
                      (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                      (HasType @x6 Prims.unit))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Pulse.Lib.Vec.vec @x0))
                         ;; def=Pulse.Lib.Vec.fsti(42,13-147,18); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                         (= (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
                            ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                            (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5) @x8))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.nat)
                               ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                               (Valid
                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                                (FStar.SizeT.fits @x9))
                               ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                               (= (FStar.SizeT.v @x2) @x9))
                              ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(147,30-147,38)
                              (or
                               label_1
                               ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(145,12-147,16)
                               (<
                                (BoxInt_proj_0 (FStar.SizeT.v @x2))
                                (BoxInt_proj_0
                                 (FStar.Seq.Base.length
                                  U_zero
                                  @x0
                                  (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.write_ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(90,37-90,38); use=Pulse.Lib.Vec.fst(90,37-90,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(91,12-93,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fst(94,1-101,31): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.write_ref] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(93,34-93,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(93,34-93,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(93,24-93,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(93,24-93,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.write_ref, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(90,37-90,38); use=Pulse.Lib.Vec.fst(90,37-90,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)).
;   v == vc
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.write_ref] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4)))))
      ;; def=Pulse.Lib.Vec.fst(96,18-97,20); use=Pulse.Lib.Vec.fst(96,18-97,20)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(96,18-97,20); use=Pulse.Lib.Vec.fst(96,18-97,20)
       (= (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4) @x6)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.write_ref, 3)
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(90,37-90,38); use=Pulse.Lib.Vec.fst(90,37-90,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (__: Prims.unit) (_s'11: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'11 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)).
;   vc == v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.write_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x11 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x10 @x5 @x2 @x3)))
      ;; def=Pulse.Lib.Vec.fst(100,18-101,28); use=Pulse.Lib.Vec.fst(100,18-101,28)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(100,18-101,28); use=Pulse.Lib.Vec.fst(100,18-101,28)
       (= @x6 (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.write_ref, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(90,37-90,38); use=Pulse.Lib.Vec.fst(90,37-90,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(90,6-90,54); use=Pulse.Lib.Vec.fst(90,6-90,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(88,38-98,28); use=Pulse.Lib.Vec.fst(88,38-98,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (__: Prims.unit) (_s'11: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'11 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: Prims.unit).
;   _s'11 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.write_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x11 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x10 @x5 @x2 @x3))
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.Vec.fst(90,25-93,40); use=Pulse.Lib.Vec.fst(90,21-93,40)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(90,25-93,40); use=Pulse.Lib.Vec.fst(90,21-93,40)
       (=
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x10)
        (FStar.Seq.Base.upd
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
         (FStar.SizeT.v @x2)
         @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.write_ref, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(150,34-150,35); use=Pulse.Lib.Vec.fsti(150,34-150,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (i: FStar.SizeT.t)
;   (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(153,10-154,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(149,0-154,44): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(153,34-153,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(153,34-153,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(153,24-153,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(153,24-153,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(150,34-150,35); use=Pulse.Lib.Vec.fsti(150,34-150,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(150,2-150,50); use=Pulse.Lib.Vec.fsti(150,2-150,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_67f2a21a631f66e2dadbe38d567e9810 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(153,24-153,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named refinement_kinding_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(153,24-153,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(153,24-153,27)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x2
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named refinement_interpretation_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
; haseq for Tm_refine_67f2a21a631f66e2dadbe38d567e9810
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(153,24-153,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1))))
    :qid haseqTm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named haseqTm_refine_67f2a21a631f66e2dadbe38d567e9810))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (v: Pulse.Lib.Vec.vec a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (x: a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (s:
;           FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;           (x: a).
;           (* - Could not prove post-condition *)
;           forall (any_result: FStar.Seq.Base.seq a).
;             s == any_result ==>
;             (forall (pure_result: Prims.nat).
;                 FStar.SizeT.fits pure_result ==>
;                 FStar.SizeT.v i == pure_result ==>
;                 FStar.SizeT.v i < FStar.Seq.Base.length s /\
;                 (forall (return_val: n: Prims.nat{n < FStar.Seq.Base.length s}).
;                     return_val == FStar.SizeT.v i ==>
;                     FStar.SizeT.v i == return_val ==>
;                     (forall (any_result: FStar.Seq.Base.seq a).
;                         FStar.Seq.Base.upd s (FStar.SizeT.v i) x == any_result ==>
;                         (forall (any_result: Pulse.Lib.Core.slprop).
;                             Pulse.Lib.Vec.pts_to v (FStar.Seq.Base.upd s (FStar.SizeT.v i) x) ==
;                             any_result ==>
;                             (forall (any_result: FStar.Seq.Base.seq a).
;                                 s == any_result ==>
;                                 (forall (pure_result: Prims.nat).
;                                     FStar.SizeT.fits pure_result ==>
;                                     FStar.SizeT.v i == pure_result ==>
;                                     FStar.SizeT.v i < FStar.Seq.Base.length s))))))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.replace_i’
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
   ;; def=Pulse.Lib.Vec.fsti(149,0-154,44); use=Pulse.Lib.Vec.fsti(149,0-154,44)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(149,17-154,44); use=Pulse.Lib.Vec.fsti(149,17-154,44)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Vec.vec @x0))
         ;; def=Pulse.Lib.Vec.fsti(149,27-154,44); use=Pulse.Lib.Vec.fsti(149,27-154,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(149,37-154,44); use=Pulse.Lib.Vec.fsti(149,37-154,44)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.Vec.fsti(149,46-154,44); use=Pulse.Lib.Vec.fsti(149,46-154,44)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                   (HasType @x5 @x0))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
                      ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                      (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4) @x6))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(153,34-153,35)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.nat)
                         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(153,34-153,35)
                         (Valid
                          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(153,34-153,35)
                          (FStar.SizeT.fits @x7))
                         ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(153,24-153,38)
                         (= (FStar.SizeT.v @x2) @x7))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                        (and
                         ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(153,30-153,38)
                         (or
                          label_1
                          ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(153,30-153,38)
                          (<
                           (BoxInt_proj_0 (FStar.SizeT.v @x2))
                           (BoxInt_proj_0
                            (FStar.Seq.Base.length
                             U_zero
                             @x0
                             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
                         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x4))
                             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                             (= @x8 (FStar.SizeT.v @x2))
                             ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                             (= (FStar.SizeT.v @x2) @x8))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 (FStar.Seq.Base.seq U_zero @x0))
                                ;; def=Pulse.Lib.Vec.fsti(44,3-153,27); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                                (=
                                 (FStar.Seq.Base.upd
                                  U_zero
                                  @x0
                                  (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
                                  (FStar.SizeT.v @x2)
                                  @x3)
                                 @x9))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Pulse.Lib.Core.slprop)
                                   ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                                   (=
                                    (Pulse.Lib.Vec.pts_to
                                     @x0
                                     @x1
                                     (BoxReal 1.0)
                                     (FStar.Seq.Base.upd
                                      U_zero
                                      @x0
                                      (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
                                      (FStar.SizeT.v @x2)
                                      @x3))
                                    @x10))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 (FStar.Seq.Base.seq U_zero @x0))
                                      ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=Pulse.Lib.Vec.fsti(153,10-154,44)
                                      (=
                                       (FStar.Ghost.reveal
                                        U_zero
                                        (FStar.Seq.Base.seq U_zero @x0)
                                        @x4)
                                       @x11))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(154,39-154,40)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.nat)
                                         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(154,39-154,40)
                                         (Valid
                                          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(154,39-154,40)
                                          (FStar.SizeT.fits @x12))
                                         ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Vec.fsti(154,27-154,43)
                                         (= (FStar.SizeT.v @x2) @x12))
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(154,35-154,43)
                                        (or
                                         label_2
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(154,35-154,43)
                                         (<
                                          (BoxInt_proj_0 (FStar.SizeT.v @x2))
                                          (BoxInt_proj_0
                                           (FStar.Seq.Base.length
                                            U_zero
                                            @x0
                                            (FStar.Ghost.reveal
                                             U_zero
                                             (FStar.Seq.Base.seq U_zero @x0)
                                             @x4))))))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7))))
                       :qid @query.6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.replace_i, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(107,37-107,38); use=Pulse.Lib.Vec.fst(107,37-107,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (v: Pulse.Lib.Vec.vec a)
;   (i: FStar.SizeT.t)
;   (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(110,10-111,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fst(112,1-115,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(110,34-110,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(110,34-110,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(110,24-110,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(110,24-110,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd (Universe Term Term Term) Term)
; haseq for Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; Lemma: FStar.Seq.Base.lemma_index_upd1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Seq.Base.fsti(140,11-140,37); use=FStar.Seq.Base.fsti(140,11-140,37)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3) @x4))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3))
    :qid lemma_FStar.Seq.Base.lemma_index_upd1))
  :named lemma_FStar.Seq.Base.lemma_index_upd1))
; Lemma: FStar.Seq.Base.lemma_index_upd2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(145,11-145,45); use=FStar.Seq.Base.fsti(145,11-145,45)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x5)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_upd2))
  :named lemma_FStar.Seq.Base.lemma_index_upd2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(143,80-143,84); use=FStar.Seq.Base.fsti(143,80-143,84)
      (not (= @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(143,88-143,100); use=FStar.Seq.Base.fsti(143,88-143,100)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(107,37-107,38); use=Pulse.Lib.Vec.fst(107,37-107,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (v: Pulse.Lib.Vec.vec a) (i: FStar.SizeT.t) (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s}) (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'9: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'9 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)).
;   _s'9 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2)))))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x9 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x8 @x4 @x2 @x3)))
      ;; def=Pulse.Lib.Vec.fst(107,25-110,40); use=Pulse.Lib.Vec.fst(106,31-114,21)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(107,25-110,40); use=Pulse.Lib.Vec.fst(106,31-114,21)
       (=
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x8)
        (FStar.Seq.Base.upd
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
         (FStar.SizeT.v @x2)
         @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(107,37-107,38); use=Pulse.Lib.Vec.fst(107,37-107,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (v: Pulse.Lib.Vec.vec a) (i: FStar.SizeT.t) (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s}) (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'9: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'9 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Vec.fst(115,2-115,3): check_return
; @Pulse.Lib.Vec.fst(115,2-115,3): Tm_Return
; @Pulse.Lib.Vec.fst(114,2-115,3): check_bind
; @Pulse.Lib.Vec.fst(114,2-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(114,2-115,3): check_bind
; @Pulse.Lib.Vec.fst(114,2-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(112,1-115,3): check_bind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(112,1-115,3): check_tot_bind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2)))))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x9 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x8 @x4 @x2 @x3))
       (HasType @x10 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(110,34-110,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(110,34-110,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(110,24-110,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(110,24-110,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(107,37-107,38); use=Pulse.Lib.Vec.fst(107,37-107,38)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,6-107,54); use=Pulse.Lib.Vec.fst(107,6-107,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(106,31-114,27); use=Pulse.Lib.Vec.fst(106,31-114,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
(declare-fun Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
      (=
       @x2
       (FStar.Seq.Base.index
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; haseq for Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; Encoding query formula : forall (a: Type0) (v: Pulse.Lib.Vec.vec a) (i: FStar.SizeT.t) (x: a)
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s}) (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'9: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'9 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: a)
;   (__: Prims.squash (__ == FStar.Seq.Base.index s (FStar.SizeT.v i))).
;   __ == FStar.Seq.Base.index s (FStar.SizeT.v i)
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(115,2-115,3): check_return
; @Pulse.Lib.Vec.fst(115,2-115,3): Tm_Return
; @Pulse.Lib.Vec.fst(114,2-115,3): check_bind
; @Pulse.Lib.Vec.fst(114,2-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(114,2-115,3): check_bind
; @Pulse.Lib.Vec.fst(114,2-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(112,1-115,3): check_bind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_Bind
; @Pulse.Lib.Vec.fst(112,1-115,3): check_tot_bind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(112,1-115,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Vec.vec @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x2)))))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x9 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x8 @x4 @x2 @x3))
       (HasType @x10 @x0)
       (HasType @x11 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x10 @x0 @x4 @x2)))
      ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(107,25-111,42); use=Pulse.Lib.Vec.fst(107,21-111,42)
       (=
        @x10
        (FStar.Seq.Base.index
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
         (FStar.SizeT.v @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(158,34-158,35); use=Pulse.Lib.Vec.fsti(158,34-158,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fsti(159,12-163,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fsti(156,0-163,44): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(162,34-162,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(162,34-162,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(162,24-162,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(162,24-162,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.0, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fsti(158,34-158,35); use=Pulse.Lib.Vec.fsti(158,34-158,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(158,2-158,50); use=Pulse.Lib.Vec.fsti(158,2-158,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_67f2a21a631f66e2dadbe38d567e9810 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(162,24-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named refinement_kinding_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(162,24-162,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(162,24-162,27)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x2
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named refinement_interpretation_Tm_refine_67f2a21a631f66e2dadbe38d567e9810))
; haseq for Tm_refine_67f2a21a631f66e2dadbe38d567e9810
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(162,24-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x1))))
    :qid haseqTm_refine_67f2a21a631f66e2dadbe38d567e9810))
  :named haseqTm_refine_67f2a21a631f66e2dadbe38d567e9810))
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (i: FStar.SizeT.t).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (x: a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a)).
;           (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;           forall (s:
;             FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;             (x: a).
;             (* - Could not prove post-condition *)
;             forall (any_result: Pulse.Lib.Vec.vec a).
;               v == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   s == any_result ==>
;                   (forall (pure_result: Prims.nat).
;                       FStar.SizeT.fits pure_result ==>
;                       FStar.SizeT.v i == pure_result ==>
;                       FStar.SizeT.v i < FStar.Seq.Base.length s /\
;                       (forall (return_val: n: Prims.nat{n < FStar.Seq.Base.length s}).
;                           return_val == FStar.SizeT.v i ==>
;                           FStar.SizeT.v i == return_val ==>
;                           (forall (any_result: FStar.Seq.Base.seq a).
;                               FStar.Seq.Base.upd s (FStar.SizeT.v i) x == any_result ==>
;                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                   Pulse.Lib.Vec.pts_to v (FStar.Seq.Base.upd s (FStar.SizeT.v i) x) ==
;                                   any_result ==>
;                                   (forall (any_result: FStar.Seq.Base.seq a).
;                                       s == any_result ==>
;                                       (forall (pure_result: Prims.nat).
;                                           FStar.SizeT.fits pure_result ==>
;                                           FStar.SizeT.v i == pure_result ==>
;                                           FStar.SizeT.v i < FStar.Seq.Base.length s)))))))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Vec.replace_i_ref’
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
   ;; def=Pulse.Lib.Vec.fsti(156,0-163,44); use=Pulse.Lib.Vec.fsti(156,0-163,44)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Vec.fsti(156,21-163,44); use=Pulse.Lib.Vec.fsti(156,21-163,44)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
         ;; def=Pulse.Lib.Vec.fsti(156,31-163,44); use=Pulse.Lib.Vec.fsti(156,31-163,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.SizeT.t Dummy_value))
            ;; def=Pulse.Lib.Vec.fsti(156,49-163,44); use=Pulse.Lib.Vec.fsti(156,49-163,44)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.Vec.fsti(156,58-163,44); use=Pulse.Lib.Vec.fsti(156,58-163,44)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
                  ;; def=Pulse.Lib.Vec.fsti(157,6-163,44); use=Pulse.Lib.Vec.fsti(157,6-163,44)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and
                      (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
                      (HasType @x6 @x0))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Pulse.Lib.Vec.vec @x0))
                         ;; def=Pulse.Lib.Vec.fsti(42,13-162,18); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                         (= (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
                            ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                            (= (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5) @x8))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(162,34-162,35)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.nat)
                               ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(162,34-162,35)
                               (Valid
                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(162,34-162,35)
                                (FStar.SizeT.fits @x9))
                               ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.Vec.fsti(162,24-162,38)
                               (= (FStar.SizeT.v @x2) @x9))
                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                              (and
                               ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(162,30-162,38)
                               (or
                                label_1
                                ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fsti(162,30-162,38)
                                (<
                                 (BoxInt_proj_0 (FStar.SizeT.v @x2))
                                 (BoxInt_proj_0
                                  (FStar.Seq.Base.length
                                   U_zero
                                   @x0
                                   (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))
                               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x10
                                    (Tm_refine_67f2a21a631f66e2dadbe38d567e9810 @x0 @x5))
                                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                   (= @x10 (FStar.SizeT.v @x2))
                                   ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                   (= (FStar.SizeT.v @x2) @x10))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 (FStar.Seq.Base.seq U_zero @x0))
                                      ;; def=Pulse.Lib.Vec.fsti(44,3-162,27); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                      (=
                                       (FStar.Seq.Base.upd
                                        U_zero
                                        @x0
                                        (FStar.Ghost.reveal
                                         U_zero
                                         (FStar.Seq.Base.seq U_zero @x0)
                                         @x5)
                                        (FStar.SizeT.v @x2)
                                        @x3)
                                       @x11))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Pulse.Lib.Core.slprop)
                                         ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                         (=
                                          (Pulse.Lib.Vec.pts_to
                                           @x0
                                           (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4)
                                           (BoxReal 1.0)
                                           (FStar.Seq.Base.upd
                                            U_zero
                                            @x0
                                            (FStar.Ghost.reveal
                                             U_zero
                                             (FStar.Seq.Base.seq U_zero @x0)
                                             @x5)
                                            (FStar.SizeT.v @x2)
                                            @x3))
                                          @x12))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (FStar.Seq.Base.seq U_zero @x0))
                                            ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=Pulse.Lib.Vec.fsti(159,12-163,44)
                                            (=
                                             (FStar.Ghost.reveal
                                              U_zero
                                              (FStar.Seq.Base.seq U_zero @x0)
                                              @x5)
                                             @x13))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Vec.fsti(163,39-163,40)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.nat)
                                               ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(163,39-163,40)
                                               (Valid
                                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fsti(163,39-163,40)
                                                (FStar.SizeT.fits @x14))
                                               ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Vec.fsti(163,27-163,43)
                                               (= (FStar.SizeT.v @x2) @x14))
                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(163,35-163,43)
                                              (or
                                               label_2
                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Vec.fsti(163,35-163,43)
                                               (<
                                                (BoxInt_proj_0 (FStar.SizeT.v @x2))
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length
                                                  U_zero
                                                  @x0
                                                  (FStar.Ghost.reveal
                                                   U_zero
                                                   (FStar.Seq.Base.seq U_zero @x0)
                                                   @x5))))))
                                             :qid @query.13)))
                                          :qid @query.12)))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9))))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(123,12-127,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Vec.fst(128,1-137,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(126,34-126,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(126,34-126,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(126,24-126,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(126,24-126,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a))
;   (i: FStar.SizeT.t)
;   (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)).
;   v == vc
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4)))))
      ;; def=Pulse.Lib.Vec.fst(130,18-131,20); use=Pulse.Lib.Vec.fst(130,18-131,20)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(130,18-131,20); use=Pulse.Lib.Vec.fst(130,18-131,20)
       (= (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4) @x6)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'13: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'13 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)).
;   vc == v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 @x0)
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x9
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (FStar.SizeT.v @x2)))))
       (HasType @x11 Prims.unit)
       (HasType @x12 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x13 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x12 @x5 @x2 @x3)))
      ;; def=Pulse.Lib.Vec.fst(135,18-136,19); use=Pulse.Lib.Vec.fst(135,18-136,19)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(135,18-136,19); use=Pulse.Lib.Vec.fst(135,18-136,19)
       (= @x6 (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'13: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'13 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: Prims.unit).
;   _s'13 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 @x0)
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x9
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (FStar.SizeT.v @x2)))))
       (HasType @x11 Prims.unit)
       (HasType @x12 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x13 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x12 @x5 @x2 @x3))
       (HasType @x14 Prims.unit))
      ;; def=Pulse.Lib.Vec.fst(122,22-126,40); use=Pulse.Lib.Vec.fst(122,18-126,40)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(122,22-126,40); use=Pulse.Lib.Vec.fst(122,18-126,40)
       (=
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x12)
        (FStar.Seq.Base.upd
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
         (FStar.SizeT.v @x2)
         @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'13: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'13 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: Prims.unit) (__: a).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==> FStar.SizeT.v i < FStar.Seq.Base.length s
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Vec.fst(137,2-137,3): check_return
; @Pulse.Lib.Vec.fst(137,2-137,3): Tm_Return
; @Pulse.Lib.Vec.fst(135,2-136,22): check_bind
; @Pulse.Lib.Vec.fst(135,2-136,22): Tm_Bind
; @Pulse.Lib.Vec.fst(135,2-136,22): check_assert
; @Pulse.Lib.Vec.fst(135,2-136,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(134,2-134,31): check_assert
; @Pulse.Lib.Vec.fst(134,2-134,31): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(133,2-137,3): check_bind
; @Pulse.Lib.Vec.fst(133,2-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(133,2-137,3): check_bind
; @Pulse.Lib.Vec.fst(133,2-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(131,24-137,3): check_bind
; @Pulse.Lib.Vec.fst(131,24-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(131,24-137,3): check_tot_bind
; @Pulse.Lib.Vec.fst(131,24-137,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(130,2-131,23): check_bind
; @Pulse.Lib.Vec.fst(130,2-131,23): Tm_Bind
; @Pulse.Lib.Vec.fst(130,2-131,23): check_assert
; @Pulse.Lib.Vec.fst(130,2-131,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(128,1-137,3): check_bind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(128,1-137,3): check_tot_bind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 @x0)
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x9
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (FStar.SizeT.v @x2)))))
       (HasType @x11 Prims.unit)
       (HasType @x12 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x13 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x12 @x5 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 @x0)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(126,34-126,35)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Vec.fst(126,34-126,35)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(126,24-126,27)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Vec.fst(126,24-126,27)
       (<
        (BoxInt_proj_0 (FStar.SizeT.v @x2))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6a546452e4435bf59311742052136d07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_kinding_Tm_refine_6a546452e4435bf59311742052136d07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Vec.fst(122,34-122,35); use=Pulse.Lib.Vec.fst(122,34-122,35)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
  :named refinement_interpretation_Tm_refine_6a546452e4435bf59311742052136d07))
; haseq for Tm_refine_6a546452e4435bf59311742052136d07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,2-122,51); use=Pulse.Lib.Vec.fst(122,2-122,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a546452e4435bf59311742052136d07 @x0 @x1))))
    :qid haseqTm_refine_6a546452e4435bf59311742052136d07))
  :named haseqTm_refine_6a546452e4435bf59311742052136d07))
(declare-fun Tm_refine_6babe1471f5e42818370ad46c379d9f6 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_kinding_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
      (=
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
       (FStar.Seq.Base.upd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x4)
        (FStar.SizeT.v @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named refinement_interpretation_Tm_refine_6babe1471f5e42818370ad46c379d9f6))
; haseq for Tm_refine_6babe1471f5e42818370ad46c379d9f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(120,42-133,28); use=Pulse.Lib.Vec.fst(120,42-133,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
  :named haseqTm_refine_6babe1471f5e42818370ad46c379d9f6))
(declare-fun Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_kinding_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
      (=
       @x2
       (FStar.Seq.Base.index
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named refinement_interpretation_Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; haseq for Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
  :named haseqTm_refine_42f4c3ad4312109a6a77bc0fd21975cc))
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Reference.ref (Pulse.Lib.Vec.vec a)) (i: FStar.SizeT.t) (x: a)
;   (v: FStar.Ghost.erased (Pulse.Lib.Vec.vec a))
;   (s: FStar.Ghost.erased (FStar.Seq.Base.seq a) {FStar.SizeT.v i < FStar.Seq.Base.length s})
;   (vc: Pulse.Lib.Vec.vec a) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p vc v)) (__: Prims.unit)
;   (y: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p y (FStar.Seq.Base.index s (FStar.SizeT.v i))))
;   (__: Prims.unit) (_s'13: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__: Prims.squash (_s'13 == FStar.Seq.Base.upd s (FStar.SizeT.v i) x)) (__: Prims.unit) (__: a)
;   (__: Prims.squash (__ == FStar.Seq.Base.index s (FStar.SizeT.v i))).
;   __ == FStar.Seq.Base.index s (FStar.SizeT.v i)
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(137,2-137,3): check_return
; @Pulse.Lib.Vec.fst(137,2-137,3): Tm_Return
; @Pulse.Lib.Vec.fst(135,2-136,22): check_bind
; @Pulse.Lib.Vec.fst(135,2-136,22): Tm_Bind
; @Pulse.Lib.Vec.fst(135,2-136,22): check_assert
; @Pulse.Lib.Vec.fst(135,2-136,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(134,2-134,31): check_assert
; @Pulse.Lib.Vec.fst(134,2-134,31): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(133,2-137,3): check_bind
; @Pulse.Lib.Vec.fst(133,2-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(133,2-137,3): check_bind
; @Pulse.Lib.Vec.fst(133,2-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(131,24-137,3): check_bind
; @Pulse.Lib.Vec.fst(131,24-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(131,24-137,3): check_tot_bind
; @Pulse.Lib.Vec.fst(131,24-137,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(130,2-131,23): check_bind
; @Pulse.Lib.Vec.fst(130,2-131,23): Tm_Bind
; @Pulse.Lib.Vec.fst(130,2-131,23): check_assert
; @Pulse.Lib.Vec.fst(130,2-131,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(128,1-137,3): check_bind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_Bind
; @Pulse.Lib.Vec.fst(128,1-137,3): check_tot_bind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(128,1-137,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.replace_i_ref] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Reference.ref U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Vec.vec @x0)))
       (HasType @x5 (Tm_refine_6a546452e4435bf59311742052136d07 @x2 @x0))
       (HasType @x6 (Pulse.Lib.Vec.vec @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Vec.vec @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Vec.vec @x0) @x4))))
       (HasType @x8 Prims.unit)
       (HasType @x9 @x0)
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          @x0
          @x9
          (FStar.Seq.Base.index
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (FStar.SizeT.v @x2)))))
       (HasType @x11 Prims.unit)
       (HasType @x12 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x13 (Tm_refine_6babe1471f5e42818370ad46c379d9f6 @x0 @x12 @x5 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 @x0)
       (HasType @x16 (Tm_refine_42f4c3ad4312109a6a77bc0fd21975cc @x15 @x0 @x5 @x2)))
      ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(122,22-127,42); use=Pulse.Lib.Vec.fst(122,18-127,42)
       (=
        @x15
        (FStar.Seq.Base.index
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
         (FStar.SizeT.v @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.replace_i_ref, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Vec.lvec (Term Term) Term)
(declare-fun Tm_refine_6284c72906c7022487cfecc12150c321 (Term Term) Term)
; Equation for Pulse.Lib.Vec.lvec
;;; Fact-ids: Name Pulse.Lib.Vec.lvec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(36,5-36,9); use=Pulse.Lib.Vec.fsti(36,5-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Vec.lvec @x0 @x1) (Tm_refine_6284c72906c7022487cfecc12150c321 @x0 @x1))
    :pattern ((Pulse.Lib.Vec.lvec @x0 @x1))
    :qid equation_Pulse.Lib.Vec.lvec))
  :named equation_Pulse.Lib.Vec.lvec))
; haseq for Tm_refine_6284c72906c7022487cfecc12150c321
;;; Fact-ids: Name Pulse.Lib.Vec.lvec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(36,30-36,55); use=Pulse.Lib.Vec.fsti(36,30-36,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6284c72906c7022487cfecc12150c321 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.Lib.Vec.vec @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6284c72906c7022487cfecc12150c321 @x0 @x1))))
    :qid haseqTm_refine_6284c72906c7022487cfecc12150c321))
  :named haseqTm_refine_6284c72906c7022487cfecc12150c321))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Vec.lvec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(36,30-36,55); use=Pulse.Lib.Vec.fsti(36,30-36,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6284c72906c7022487cfecc12150c321 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Vec.vec @x2))
      ;; def=Pulse.Lib.Vec.fsti(36,40-36,53); use=Pulse.Lib.Vec.fsti(36,40-36,53)
      (= (Pulse.Lib.Vec.length @x2 @x1) @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6284c72906c7022487cfecc12150c321 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6284c72906c7022487cfecc12150c321))
  :named refinement_interpretation_Tm_refine_6284c72906c7022487cfecc12150c321))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Vec.lvec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(36,30-36,55); use=Pulse.Lib.Vec.fsti(36,30-36,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6284c72906c7022487cfecc12150c321 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6284c72906c7022487cfecc12150c321 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6284c72906c7022487cfecc12150c321))
  :named refinement_kinding_Tm_refine_6284c72906c7022487cfecc12150c321))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Vec.lvec; Namespace Pulse.Lib.Vec
(assert
 (! ;; def=Pulse.Lib.Vec.fsti(36,5-36,9); use=Pulse.Lib.Vec.fsti(36,5-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 Prims.nat))
     (HasType (Pulse.Lib.Vec.lvec @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Vec.lvec @x0 @x1))
    :qid typing_Pulse.Lib.Vec.lvec))
  :named typing_Pulse.Lib.Vec.lvec))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Prims.eqtype)
;   (l: FStar.SizeT.t)
;   (a1: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l))
;   (a2: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l))
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (s1: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (s2: FStar.Ghost.erased (FStar.Seq.Base.seq t)).
;   (Pulse.Lib.Vec.length a1 == FStar.SizeT.v l ==> Pulse.Lib.Array.Core.length a1 == FStar.SizeT.v l) /\
;   (Pulse.Lib.Vec.length a2 == FStar.SizeT.v l ==> Pulse.Lib.Array.Core.length a2 == FStar.SizeT.v l)
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(158,10-158,19): core_check_term_at_type
; @Pulse.Lib.Vec.fst(158,10-158,27): st
; @Pulse.Lib.Vec.fst(158,10-158,27): Tm_ST
; @Pulse.Lib.Vec.fst(157,28-161,3): check_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_Bind
; @Pulse.Lib.Vec.fst(157,28-161,3): check_tot_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(157,2-157,27): check_assert
; @Pulse.Lib.Vec.fst(157,2-157,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-156,27): check_assert
; @Pulse.Lib.Vec.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-161,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.compare] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType @x2 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x3 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0))))
      ;; def=Pulse.Lib.Array.Core.fsti(42,36-42,49); use=Pulse.Lib.Array.Core.fsti(42,36-42,49)
      (and
       (implies
        ;; def=Pulse.Lib.Vec.fsti(36,40-36,53); use=Pulse.Lib.Vec.fsti(36,40-36,53)
        (= (Pulse.Lib.Vec.length @x0 @x2) (FStar.SizeT.v @x1))
        ;; def=Pulse.Lib.Array.Core.fsti(42,36-42,49); use=Pulse.Lib.Array.Core.fsti(42,36-42,49)
        (or
         label_1
         ;; def=Pulse.Lib.Array.Core.fsti(42,36-42,49); use=Pulse.Lib.Array.Core.fsti(42,36-42,49)
         (= (Pulse.Lib.Array.Core.length U_zero @x0 @x2) (FStar.SizeT.v @x1))))
       (implies
        ;; def=Pulse.Lib.Vec.fsti(36,40-36,53); use=Pulse.Lib.Vec.fsti(36,40-36,53)
        (= (Pulse.Lib.Vec.length @x0 @x3) (FStar.SizeT.v @x1))
        ;; def=Pulse.Lib.Array.Core.fsti(42,36-42,49); use=Pulse.Lib.Array.Core.fsti(42,36-42,49)
        (or
         label_2
         ;; def=Pulse.Lib.Array.Core.fsti(42,36-42,49); use=Pulse.Lib.Array.Core.fsti(42,36-42,49)
         (= (Pulse.Lib.Array.Core.length U_zero @x0 @x3) (FStar.SizeT.v @x1))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.compare, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c3e64eab968398a638758f86de06c2f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c3e64eab968398a638758f86de06c2f1))
  :named refinement_kinding_Tm_refine_c3e64eab968398a638758f86de06c2f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
      (iff
       ;; def=Pulse.Lib.Array.fsti(41,11-41,14); use=Pulse.Lib.Array.fsti(41,11-41,14)
       (BoxBool_proj_0 @x2)
       ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
       (Valid
        ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
        (FStar.Seq.Base.equal
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c3e64eab968398a638758f86de06c2f1))
  :named refinement_interpretation_Tm_refine_c3e64eab968398a638758f86de06c2f1))
; haseq for Tm_refine_c3e64eab968398a638758f86de06c2f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c3e64eab968398a638758f86de06c2f1))
  :named haseqTm_refine_c3e64eab968398a638758f86de06c2f1))
; Encoding query formula : forall (t: Prims.eqtype) (l: FStar.SizeT.t) (a1: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l))
;   (a2: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l)) (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm) (s1: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (s2: FStar.Ghost.erased (FStar.Seq.Base.seq t)) (r: Prims.bool)
;   (__: Prims.squash (r <==> FStar.Seq.Base.equal s1 s2)).
;   r <==> FStar.Seq.Base.equal s1 s2
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(161,2-161,3): check_return
; @Pulse.Lib.Vec.fst(161,2-161,3): Tm_Return
; @Pulse.Lib.Vec.fst(160,2-160,25): check_assert
; @Pulse.Lib.Vec.fst(160,2-160,25): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(159,2-159,25): check_assert
; @Pulse.Lib.Vec.fst(159,2-159,25): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(157,28-161,3): check_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_Bind
; @Pulse.Lib.Vec.fst(157,28-161,3): check_tot_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(157,2-157,27): check_assert
; @Pulse.Lib.Vec.fst(157,2-157,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-156,27): check_assert
; @Pulse.Lib.Vec.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-161,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.compare] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType @x2 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x3 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x8 Prims.bool)
       (HasType @x9 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x8 @x0 @x6 @x7)))
      ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
       (iff
        ;; def=Pulse.Lib.Vec.fst(154,11-154,14); use=Pulse.Lib.Vec.fst(154,11-154,14)
        (BoxBool_proj_0 @x8)
        ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
        (Valid
         ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x6)
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x7))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.compare, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c3e64eab968398a638758f86de06c2f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c3e64eab968398a638758f86de06c2f1))
  :named refinement_kinding_Tm_refine_c3e64eab968398a638758f86de06c2f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
      (iff
       ;; def=Pulse.Lib.Array.fsti(41,11-41,14); use=Pulse.Lib.Array.fsti(41,11-41,14)
       (BoxBool_proj_0 @x2)
       ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
       (Valid
        ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
        (FStar.Seq.Base.equal
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c3e64eab968398a638758f86de06c2f1))
  :named refinement_interpretation_Tm_refine_c3e64eab968398a638758f86de06c2f1))
; haseq for Tm_refine_c3e64eab968398a638758f86de06c2f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Vec.fst(144,20-157,26); use=Pulse.Lib.Vec.fst(144,20-157,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c3e64eab968398a638758f86de06c2f1))
  :named haseqTm_refine_c3e64eab968398a638758f86de06c2f1))

; Encoding query formula : forall (t: Prims.eqtype) (l: FStar.SizeT.t) (a1: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l))
;   (a2: Pulse.Lib.Vec.lvec t (FStar.SizeT.v l)) (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm) (s1: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (s2: FStar.Ghost.erased (FStar.Seq.Base.seq t)) (r: Prims.bool)
;   (__: Prims.squash (r <==> FStar.Seq.Base.equal s1 s2)) (__: Prims.bool)
;   (__: Prims.squash (__ <==> FStar.Seq.Base.equal s1 s2)).
;   __ <==> FStar.Seq.Base.equal s1 s2
; Context: While encoding a query
; @Pulse.Lib.Vec.fst(161,2-161,3): check_return
; @Pulse.Lib.Vec.fst(161,2-161,3): Tm_Return
; @Pulse.Lib.Vec.fst(160,2-160,25): check_assert
; @Pulse.Lib.Vec.fst(160,2-160,25): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(159,2-159,25): check_assert
; @Pulse.Lib.Vec.fst(159,2-159,25): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(157,28-161,3): check_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_Bind
; @Pulse.Lib.Vec.fst(157,28-161,3): check_tot_bind
; @Pulse.Lib.Vec.fst(157,28-161,3): Tm_TotBind
; @Pulse.Lib.Vec.fst(157,2-157,27): check_assert
; @Pulse.Lib.Vec.fst(157,2-157,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-156,27): check_assert
; @Pulse.Lib.Vec.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Vec.fst(156,2-161,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Vec.compare] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType @x2 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x3 (Pulse.Lib.Vec.lvec @x0 (FStar.SizeT.v @x1)))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x8 Prims.bool)
       (HasType @x9 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x8 @x0 @x6 @x7))
       (HasType @x10 Prims.bool)
       (HasType @x11 (Tm_refine_c3e64eab968398a638758f86de06c2f1 @x10 @x0 @x6 @x7)))
      ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
      (or
       label_1
       ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
       (iff
        ;; def=Pulse.Lib.Vec.fst(154,11-154,14); use=Pulse.Lib.Vec.fst(154,11-154,14)
        (BoxBool_proj_0 @x10)
        ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
        (Valid
         ;; def=Pulse.Lib.Vec.fst(146,39-154,35); use=Pulse.Lib.Vec.fst(146,35-154,35)
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x6)
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x7))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Vec.compare, 3)
; STATUS: unsat
