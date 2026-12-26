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

(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.iname))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.inames))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: FStar.GhostSet.lemma_equal_elim
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_elim; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
       (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fsti(98,14-98,24)
     (= @x2 @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_elim))
  :named lemma_FStar.GhostSet.lemma_equal_elim))
; Lemma: FStar.GhostSet.lemma_equal_intro
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_intro; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fsti(92,15-92,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fsti(92,26-92,45)
         (= (FStar.GhostSet.mem @u0 @x1 @x4 @x2) (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.lemma_equal_intro.1)))
     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_intro))
  :named lemma_FStar.GhostSet.lemma_equal_intro))
; Lemma: FStar.GhostSet.lemma_equal_refl
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_refl; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(102,14-102,24); use=FStar.GhostSet.fsti(102,14-102,24)
      (= @x2 @x3))
     ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
     (Valid
      ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_refl))
  :named lemma_FStar.GhostSet.lemma_equal_refl))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(23,4-23,9); use=FStar.GhostSet.fsti(23,4-23,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.equal))
  :named typing_FStar.GhostSet.equal))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames) (is2: Pulse.Lib.Core.inames).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (i: Pulse.Lib.Core.iname). FStar.GhostSet.mem i is1 <==> FStar.GhostSet.mem i is2) /\
;     (forall (pure_result: Prims.unit). is1 == is2 ==> p pure_result) ==>
;     (forall (x: Pulse.Lib.Core.iname). FStar.GhostSet.mem x is1 = FStar.GhostSet.mem x is2) /\
;     (forall (pure_result: Prims.unit). FStar.GhostSet.equal is1 is2 ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inames_ext’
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
      (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.inames))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Pervasives.fst(55,20-55,64); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Pulse.Lib.Core.iname)
             ;; def=Pulse.Lib.Pervasives.fst(55,30-55,64); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
             (iff
              ;; def=Pulse.Lib.Pervasives.fst(55,30-55,44); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 @x0))
              ;; def=Pulse.Lib.Pervasives.fst(55,50-55,64); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 @x1))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Pervasives.fst(56,19-56,29); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (or
               label_2
               ;; def=Pulse.Lib.Pervasives.fst(56,19-56,29); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Pervasives.fst(58,9-58,26)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(58,9-58,26)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(58,9-58,26)
              (=
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 @x0)
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 @x1))))
            :qid @query.4))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(58,9-58,26)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(58,9-58,26)
               (FStar.GhostSet.equal U_zero Pulse.Lib.Core.iname @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(58,4-58,34)
              (ApplyTT @x2 @x3)))
            :qid @query.5))))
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

; QUERY ID: (Pulse.Lib.Pervasives.inames_ext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.join_inames (Term Term) Term)
; Equation for Pulse.Lib.Core.emp_inames
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
     (Pulse.Lib.Core.emp_inames @u0)
     (FStar.GhostSet.empty U_zero Pulse.Lib.Core.iname))
    :pattern
     (;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
      (Pulse.Lib.Core.emp_inames @u0))
    :qid equation_Pulse.Lib.Core.emp_inames))
  :named equation_Pulse.Lib.Core.emp_inames))
; Equation for Pulse.Lib.Core.join_inames
;;; Fact-ids: Name Pulse.Lib.Core.join_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(184,4-184,15); use=Pulse.Lib.Core.fsti(184,4-184,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.join_inames @x0 @x1)
     (FStar.GhostSet.union U_zero Pulse.Lib.Core.iname @x0 @x1))
    :pattern ((Pulse.Lib.Core.join_inames @x0 @x1))
    :qid equation_Pulse.Lib.Core.join_inames))
  :named equation_Pulse.Lib.Core.join_inames))
; Lemma: FStar.GhostSet.mem_empty
;;; Fact-ids: Name FStar.GhostSet.mem_empty; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (not (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_FStar.GhostSet.mem_empty))
  :named lemma_FStar.GhostSet.mem_empty))
; Lemma: FStar.GhostSet.mem_union
;;; Fact-ids: Name FStar.GhostSet.mem_union; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fsti(58,12-58,58)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4))
      (Prims.op_BarBar (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_union))
  :named lemma_FStar.GhostSet.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(32,4-32,9); use=FStar.GhostSet.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.union @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.union))
  :named typing_FStar.GhostSet.union))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.join_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(184,4-184,15); use=Pulse.Lib.Core.fsti(184,4-184,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.inames))
     (HasType (Pulse.Lib.Core.join_inames @x0 @x1) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.join_inames @x0 @x1))
    :qid typing_Pulse.Lib.Core.join_inames))
  :named typing_Pulse.Lib.Core.join_inames))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.join_inames is1 Pulse.Lib.Core.emp_inames == is1 ==> p pure_result) ==>
;     (forall (x: Pulse.Lib.Core.iname).
;         FStar.GhostSet.mem x (Pulse.Lib.Core.join_inames is1 Pulse.Lib.Core.emp_inames) =
;         FStar.GhostSet.mem x is1) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal (Pulse.Lib.Core.join_inames is1 Pulse.Lib.Core.emp_inames) is1 ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inames_join_emp_r’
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
      (HasType @x0 Pulse.Lib.Core.inames)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Pervasives.fst(61,10-61,45); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
              (or
               label_2
               ;; def=Pulse.Lib.Pervasives.fst(61,10-61,45); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
               (= (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Pervasives.fst(62,9-62,26)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(62,9-62,26)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(62,9-62,26)
              (=
               (FStar.GhostSet.mem
                U_zero
                Pulse.Lib.Core.iname
                @x2
                (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value)))
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(62,9-62,26)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(62,9-62,26)
               (FStar.GhostSet.equal
                U_zero
                Pulse.Lib.Core.iname
                (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value))
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(62,4-62,59)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Pervasives.inames_join_emp_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Pervasives.inames_join_emp_r
;;; Fact-ids: Name Pulse.Lib.Pervasives.inames_join_emp_r; Namespace Pulse.Lib.Pervasives
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.inames)
     ;; def=Pulse.Lib.Pervasives.fst(61,10-61,45); use=Pulse.Lib.Pervasives.fst(61,10-61,45)
     (= (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value)) @x0))
    :pattern ((Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value)))
    :qid lemma_Pulse.Lib.Pervasives.inames_join_emp_r))
  :named lemma_Pulse.Lib.Pervasives.inames_join_emp_r))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.join_inames Pulse.Lib.Core.emp_inames is1 == is1 ==> p pure_result) ==>
;     (forall (x: Pulse.Lib.Core.iname).
;         FStar.GhostSet.mem x (Pulse.Lib.Core.join_inames Pulse.Lib.Core.emp_inames is1) =
;         FStar.GhostSet.mem x is1) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal (Pulse.Lib.Core.join_inames Pulse.Lib.Core.emp_inames is1) is1 ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inames_join_emp_l’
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
      (HasType @x0 Pulse.Lib.Core.inames)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Pervasives.fst(65,10-65,45); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
              (or
               label_2
               ;; def=Pulse.Lib.Pervasives.fst(65,10-65,45); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
               (= (Pulse.Lib.Core.join_inames (Pulse.Lib.Core.emp_inames Dummy_value) @x0) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Pervasives.fst(66,9-66,26)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(66,9-66,26)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(66,9-66,26)
              (=
               (FStar.GhostSet.mem
                U_zero
                Pulse.Lib.Core.iname
                @x2
                (Pulse.Lib.Core.join_inames (Pulse.Lib.Core.emp_inames Dummy_value) @x0))
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(66,9-66,26)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(66,9-66,26)
               (FStar.GhostSet.equal
                U_zero
                Pulse.Lib.Core.iname
                (Pulse.Lib.Core.join_inames (Pulse.Lib.Core.emp_inames Dummy_value) @x0)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(66,4-66,59)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Pervasives.inames_join_emp_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). Pulse.Lib.Core.join_inames is1 is1 == is1 ==> p pure_result) ==>
;     (forall (x: Pulse.Lib.Core.iname).
;         FStar.GhostSet.mem x (Pulse.Lib.Core.join_inames is1 is1) = FStar.GhostSet.mem x is1) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal (Pulse.Lib.Core.join_inames is1 is1) is1 ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inames_join_self’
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
      (HasType @x0 Pulse.Lib.Core.inames)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Pervasives.fst(69,10-69,38); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
              (or
               label_2
               ;; def=Pulse.Lib.Pervasives.fst(69,10-69,38); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
               (= (Pulse.Lib.Core.join_inames @x0 @x0) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Pervasives.fst(70,9-70,26)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(70,9-70,26)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Pervasives.fst(70,9-70,26)
              (=
               (FStar.GhostSet.mem
                U_zero
                Pulse.Lib.Core.iname
                @x2
                (Pulse.Lib.Core.join_inames @x0 @x0))
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(70,9-70,26)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Pervasives.fst(70,9-70,26)
               (FStar.GhostSet.equal
                U_zero
                Pulse.Lib.Core.iname
                (Pulse.Lib.Core.join_inames @x0 @x0)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Pervasives.fst(70,4-70,52)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Pervasives.inames_join_self, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal@tok (Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; _: erased a -> Prims.GTot a
(declare-fun Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 (Universe) Term)
; interpretation_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,13-53,36); use=FStar.Ghost.fsti(53,16-53,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 @u1))
     (and
      ;; def=FStar.Ghost.fsti(53,13-53,36); use=FStar.Ghost.fsti(53,16-53,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Ghost.erased @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 @u1)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Sealed.map_seal; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(49,15-49,33); use=FStar.Sealed.fsti(49,67-49,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Sealed.fsti(49,15-49,33); use=FStar.Sealed.fsti(49,67-49,77)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Sealed_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.Sealed_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Sealed_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; function token typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Ghost.reveal@tok @u0) (Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 @u0))
    :pattern ((FStar.Ghost.reveal@tok @u0))
    :qid function_token_typing_FStar.Ghost.reveal))
  :named function_token_typing_FStar.Ghost.reveal))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Sealed.map_seal; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(49,15-49,33); use=FStar.Sealed.fsti(49,67-49,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,13-53,36); use=FStar.Ghost.fsti(53,16-53,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 @u0) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734))
  :named kinding_Tm_ghost_arrow_587ccffd71ac9fc9ed0fa9e1c9fd7734))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
    (forall ((@x1 Term) (@x2 Term))
     (! (= (ApplyTT (ApplyTT (FStar.Ghost.reveal@tok @u0) @x1) @x2) (FStar.Ghost.reveal @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Ghost.reveal@tok @u0) @x1) @x2))
      :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
      :qid token_correspondence_FStar.Ghost.reveal.1))
    :pattern ((FStar.Ghost.reveal@tok @u0))
    :qid token_correspondence_FStar.Ghost.reveal))
  :named token_correspondence_FStar.Ghost.reveal))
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
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)






; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.reveal @u0 @x1 @x2) (ApplyTT (ApplyTT (FStar.Ghost.reveal@tok @u0) @x1) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid @kick_partial_app_310522c2eeedebbdf15e10c2b99aa7e7))
  :named @kick_partial_app_310522c2eeedebbdf15e10c2b99aa7e7))
(declare-fun
 Tm_refine_b16afb803e6853d425b5f4ba6c8afc52
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b16afb803e6853d425b5f4ba6c8afc52))
  :named refinement_kinding_Tm_refine_b16afb803e6853d425b5f4ba6c8afc52))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
      (=
       @x4
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.Ghost.reveal@tok (U_max @u3 @u2))
          (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 @u3 @u2))
         @x7)
        @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_b16afb803e6853d425b5f4ba6c8afc52))
  :named refinement_interpretation_Tm_refine_b16afb803e6853d425b5f4ba6c8afc52))
; haseq for Tm_refine_b16afb803e6853d425b5f4ba6c8afc52
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_b16afb803e6853d425b5f4ba6c8afc52))
  :named haseqTm_refine_b16afb803e6853d425b5f4ba6c8afc52))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (r: Pulse.Lib.Reference.ref (_: a -> b))
;   (x: a)
;   (f: FStar.Ghost.erased (_: a -> b))
;   (f: (_: a -> b))
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p f f))
;   (__: b)
;   (__: Prims.squash (__ == FStar.Ghost.reveal f x)).
;   __ == FStar.Ghost.reveal f x
; Context: While encoding a query
; @Pulse.Lib.Pervasives.fst(82,2-82,5): check_return
; @Pulse.Lib.Pervasives.fst(82,2-82,5): Tm_Return
; @Pulse.Lib.Pervasives.fst(80,1-82,5): check_bind
; @Pulse.Lib.Pervasives.fst(80,1-82,5): Tm_Bind
; @Pulse.Lib.Pervasives.fst(80,1-82,5): check_tot_bind
; @Pulse.Lib.Pervasives.fst(80,1-82,5): Tm_TotBind
; @Pulse.Lib.Pervasives.fst(80,1-82,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Pervasives.ref_apply] (...)’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_type b))
       (HasType
        @x2
        (Pulse.Lib.Reference.ref (U_max a b) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b)))
       (HasType @x3 @x0)
       (HasType
        @x4
        (FStar.Ghost.erased (U_max a b) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b)))
       (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          (U_max a b)
          (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b)
          @x5
          (FStar.Ghost.reveal
           (U_max a b)
           (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b)
           @x4))))
       (HasType @x7 @x1)
       (HasType @x8 (Tm_refine_b16afb803e6853d425b5f4ba6c8afc52 b a @x7 @x0 @x1 @x4 @x3)))
      ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
      (or
       label_1
       ;; def=Pulse.Lib.Pervasives.fst(76,85-79,33); use=Pulse.Lib.Pervasives.fst(76,85-79,33)
       (=
        @x7
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.Ghost.reveal@tok (U_max a b))
           (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b))
          @x4)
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

; QUERY ID: (Pulse.Lib.Pervasives.ref_apply, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(120,17-120,26); use=Pulse.Lib.Pervasives.fst(120,17-120,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(120,17-120,26); use=Pulse.Lib.Pervasives.fst(120,17-120,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Pervasives.fst(120,17-120,26); use=Pulse.Lib.Pervasives.fst(120,17-120,26)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(120,17-120,26); use=Pulse.Lib.Pervasives.fst(120,17-120,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))
; Encoding query formula : forall (b: Prims.bool)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (b == true)).
;   (match b with
;     | true -> p
;     | _ -> q) ==
;   p
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Pervasives.elim_cond_true] (...)’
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
       (HasType @x0 Prims.bool)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
      ;; def=Pulse.Lib.Pervasives.fst(123,26-123,27); use=Pulse.Lib.Pervasives.fst(123,26-123,27)
      (or
       label_1
       ;; def=Pulse.Lib.Pervasives.fst(123,26-123,27); use=Pulse.Lib.Pervasives.fst(123,26-123,27)
       (= (let ((@lb4 @x0)) (ite (= @lb4 (BoxBool true)) @x1 @x2)) @x1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Pervasives.elim_cond_true, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_616f57e023c93921420754bbdb26261e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(131,17-131,27); use=Pulse.Lib.Pervasives.fst(131,17-131,27)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_616f57e023c93921420754bbdb26261e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_616f57e023c93921420754bbdb26261e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_616f57e023c93921420754bbdb26261e))
  :named refinement_kinding_Tm_refine_616f57e023c93921420754bbdb26261e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(131,17-131,27); use=Pulse.Lib.Pervasives.fst(131,17-131,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_616f57e023c93921420754bbdb26261e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Pervasives.fst(131,17-131,27); use=Pulse.Lib.Pervasives.fst(131,17-131,27)
      (= @x2 (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_616f57e023c93921420754bbdb26261e @x2)))
    :qid refinement_interpretation_Tm_refine_616f57e023c93921420754bbdb26261e))
  :named refinement_interpretation_Tm_refine_616f57e023c93921420754bbdb26261e))
; haseq for Tm_refine_616f57e023c93921420754bbdb26261e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(131,17-131,27); use=Pulse.Lib.Pervasives.fst(131,17-131,27)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_616f57e023c93921420754bbdb26261e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_616f57e023c93921420754bbdb26261e @x0))))
    :qid haseqTm_refine_616f57e023c93921420754bbdb26261e))
  :named haseqTm_refine_616f57e023c93921420754bbdb26261e))
; Encoding query formula : forall (b: Prims.bool)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (b == false)).
;   (match b with
;     | true -> p
;     | _ -> q) ==
;   q
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Pervasives.elim_cond_false] (...)’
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
       (HasType @x0 Prims.bool)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_616f57e023c93921420754bbdb26261e @x0)))
      ;; def=Pulse.Lib.Pervasives.fst(134,26-134,27); use=Pulse.Lib.Pervasives.fst(134,26-134,27)
      (or
       label_1
       ;; def=Pulse.Lib.Pervasives.fst(134,26-134,27); use=Pulse.Lib.Pervasives.fst(134,26-134,27)
       (= (let ((@lb4 @x0)) (ite (= @lb4 (BoxBool true)) @x1 @x2)) @x2)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Pervasives.elim_cond_false, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.string () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_const_fn () Term)
; data constructor proxy: Pulse.Lib.Pervasives.Rust_const_fn
(declare-fun Pulse.Lib.Pervasives.Rust_const_fn@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_derive (Term) Term)
; Projector
(declare-fun Pulse.Lib.Pervasives.Rust_derive_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_generics_bounds (Term) Term)
; Projector
(declare-fun Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_mut_binder () Term)
; data constructor proxy: Pulse.Lib.Pervasives.Rust_mut_binder
(declare-fun Pulse.Lib.Pervasives.Rust_mut_binder@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.rust_extraction_attr () Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_const_fn ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 180) (= __@x0 Pulse.Lib.Pervasives.Rust_const_fn)))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_derive ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 187)
  (= __@x0 (Pulse.Lib.Pervasives.Rust_derive (Pulse.Lib.Pervasives.Rust_derive_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_generics_bounds ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 182)
  (=
   __@x0
   (Pulse.Lib.Pervasives.Rust_generics_bounds (Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_mut_binder ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 192) (= __@x0 Pulse.Lib.Pervasives.Rust_mut_binder)))
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 180 (Term_constr_id Pulse.Lib.Pervasives.Rust_const_fn))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_const_fn))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (= 187 (Term_constr_id (Pulse.Lib.Pervasives.Rust_derive @x0)))
    :pattern ((Pulse.Lib.Pervasives.Rust_derive @x0))
    :qid constructor_distinct_Pulse.Lib.Pervasives.Rust_derive))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_derive))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (= 182 (Term_constr_id (Pulse.Lib.Pervasives.Rust_generics_bounds @x0)))
    :pattern ((Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
    :qid constructor_distinct_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_generics_bounds))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 192 (Term_constr_id Pulse.Lib.Pervasives.Rust_mut_binder))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_mut_binder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 174 (Term_constr_id Pulse.Lib.Pervasives.rust_extraction_attr))
  :named constructor_distinct_Pulse.Lib.Pervasives.rust_extraction_attr))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_elim_Pulse.Lib.Pervasives.Rust_derive))
  :named data_elim_Pulse.Lib.Pervasives.Rust_derive))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_elim_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named data_elim_Pulse.Lib.Pervasives.Rust_generics_bounds))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(158,4-158,17); use=Pulse.Lib.Pervasives.fst(158,4-158,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Pervasives.Rust_const_fn Pulse.Lib.Pervasives.rust_extraction_attr)
    :pattern
     ((HasTypeFuel @u0 Pulse.Lib.Pervasives.Rust_const_fn Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_const_fn@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_derive@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_derive@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_generics_bounds@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_generics_bounds@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(161,4-161,19); use=Pulse.Lib.Pervasives.fst(161,4-161,19)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     Pulse.Lib.Pervasives.Rust_mut_binder
     Pulse.Lib.Pervasives.rust_extraction_attr)
    :pattern
     ((HasTypeFuel
       @u0
       Pulse.Lib.Pervasives.Rust_mut_binder
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= Pulse.Lib.Pervasives.Rust_const_fn@tok Pulse.Lib.Pervasives.Rust_const_fn)
  :named equality_tok_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= Pulse.Lib.Pervasives.Rust_mut_binder@tok Pulse.Lib.Pervasives.Rust_mut_binder)
  :named equality_tok_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(157,5-157,25); use=Pulse.Lib.Pervasives.fst(157,5-157,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Pervasives.rust_extraction_attr)
     (or
      (is-Pulse.Lib.Pervasives.Rust_const_fn @x1)
      (is-Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      (is-Pulse.Lib.Pervasives.Rust_derive @x1)
      (is-Pulse.Lib.Pervasives.Rust_mut_binder @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid fuel_guarded_inversion_Pulse.Lib.Pervasives.rust_extraction_attr))
  :named fuel_guarded_inversion_Pulse.Lib.Pervasives.rust_extraction_attr))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.rust_extraction_attr (Tm_type U_zero))
  :named kinding_Pulse.Lib.Pervasives.rust_extraction_attr@tok))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Pervasives.Rust_derive_@_0 (Pulse.Lib.Pervasives.Rust_derive @x0)) @x0)
    :pattern ((Pulse.Lib.Pervasives.Rust_derive @x0))
    :qid projection_inverse_Pulse.Lib.Pervasives.Rust_derive_@_0))
  :named projection_inverse_Pulse.Lib.Pervasives.Rust_derive_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 (Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
     @x0)
    :pattern ((Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
    :qid projection_inverse_Pulse.Lib.Pervasives.Rust_generics_bounds_@_0))
  :named projection_inverse_Pulse.Lib.Pervasives.Rust_generics_bounds_@_0))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Lib.Pervasives.Rust_derive @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid subterm_ordering_Pulse.Lib.Pervasives.Rust_derive))
  :named subterm_ordering_Pulse.Lib.Pervasives.Rust_derive))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid subterm_ordering_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named subterm_ordering_Pulse.Lib.Pervasives.Rust_generics_bounds))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.Rust_const_fn@tok Pulse.Lib.Pervasives.rust_extraction_attr)
  :named typing_tok_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.Rust_mut_binder@tok Pulse.Lib.Pervasives.rust_extraction_attr)
  :named typing_tok_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
(push) ;; push{3
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq Pulse.Lib.Pervasives.rust_extraction_attr ==>
; (forall (_0: Prims.list Prims.string).
;     (* - Failed to prove that the type\n    ‘Pulse.Lib.Pervasives.rust_extraction_attr’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;     Prims.hasEq (Prims.list Prims.string))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type Pulse.Lib.Pervasives.rust_extraction_attr’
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
   (implies
    ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(157,0-161,19)
    (Valid
     ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(157,0-161,19)
     (Prims.hasEq U_zero Pulse.Lib.Pervasives.rust_extraction_attr))
    ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(157,0-161,19)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Prims.list U_zero Prims.string))
       ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(159,27-159,38)
       (or
        label_1
        ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(157,0-161,19)
        (Valid
         ;; def=Pulse.Lib.Pervasives.fst(157,0-161,19); use=Pulse.Lib.Pervasives.fst(157,0-161,19)
         (Prims.hasEq U_zero (Prims.list U_zero Prims.string)))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Pervasives.rust_extraction_attr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.string () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_const_fn () Term)
; data constructor proxy: Pulse.Lib.Pervasives.Rust_const_fn
(declare-fun Pulse.Lib.Pervasives.Rust_const_fn@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_derive (Term) Term)
; Projector
(declare-fun Pulse.Lib.Pervasives.Rust_derive_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_generics_bounds (Term) Term)
; Projector
(declare-fun Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.Rust_mut_binder () Term)
; data constructor proxy: Pulse.Lib.Pervasives.Rust_mut_binder
(declare-fun Pulse.Lib.Pervasives.Rust_mut_binder@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Pervasives.rust_extraction_attr () Term)
(declare-fun Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds (Term) Term)
(declare-fun Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf () Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_const_fn ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 199) (= __@x0 Pulse.Lib.Pervasives.Rust_const_fn)))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_derive ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 206)
  (= __@x0 (Pulse.Lib.Pervasives.Rust_derive (Pulse.Lib.Pervasives.Rust_derive_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_generics_bounds ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 201)
  (=
   __@x0
   (Pulse.Lib.Pervasives.Rust_generics_bounds (Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Pervasives.Rust_mut_binder ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 211) (= __@x0 Pulse.Lib.Pervasives.Rust_mut_binder)))
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
; Assumption: Pulse.Lib.Pervasives.rust_extraction_attr__uu___haseq
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr__uu___haseq; Namespace Pulse.Lib.Pervasives
(assert
 (! (Valid (Prims.hasEq U_zero Pulse.Lib.Pervasives.rust_extraction_attr))
  :named assumption_Pulse.Lib.Pervasives.rust_extraction_attr__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 199 (Term_constr_id Pulse.Lib.Pervasives.Rust_const_fn))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_const_fn))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (= 206 (Term_constr_id (Pulse.Lib.Pervasives.Rust_derive @x0)))
    :pattern ((Pulse.Lib.Pervasives.Rust_derive @x0))
    :qid constructor_distinct_Pulse.Lib.Pervasives.Rust_derive))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_derive))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (= 201 (Term_constr_id (Pulse.Lib.Pervasives.Rust_generics_bounds @x0)))
    :pattern ((Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
    :qid constructor_distinct_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_generics_bounds))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 211 (Term_constr_id Pulse.Lib.Pervasives.Rust_mut_binder))
  :named constructor_distinct_Pulse.Lib.Pervasives.Rust_mut_binder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= 193 (Term_constr_id Pulse.Lib.Pervasives.rust_extraction_attr))
  :named constructor_distinct_Pulse.Lib.Pervasives.rust_extraction_attr))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_elim_Pulse.Lib.Pervasives.Rust_derive))
  :named data_elim_Pulse.Lib.Pervasives.Rust_derive))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_elim_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named data_elim_Pulse.Lib.Pervasives.Rust_generics_bounds))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(158,4-158,17); use=Pulse.Lib.Pervasives.fst(158,4-158,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Pervasives.Rust_const_fn Pulse.Lib.Pervasives.rust_extraction_attr)
    :pattern
     ((HasTypeFuel @u0 Pulse.Lib.Pervasives.Rust_const_fn Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_const_fn@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_derive@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_derive@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_generics_bounds@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_generics_bounds@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(161,4-161,19); use=Pulse.Lib.Pervasives.fst(161,4-161,19)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     Pulse.Lib.Pervasives.Rust_mut_binder
     Pulse.Lib.Pervasives.rust_extraction_attr)
    :pattern
     ((HasTypeFuel
       @u0
       Pulse.Lib.Pervasives.Rust_mut_binder
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid data_typing_intro_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
  :named data_typing_intro_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x0)
     (BoxBool (is-Pulse.Lib.Pervasives.Rust_generics_bounds @x0)))
    :pattern ((Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x0))
    :qid disc_equation_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named disc_equation_Pulse.Lib.Pervasives.Rust_generics_bounds))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= Pulse.Lib.Pervasives.Rust_const_fn@tok Pulse.Lib.Pervasives.Rust_const_fn)
  :named equality_tok_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (= Pulse.Lib.Pervasives.Rust_mut_binder@tok Pulse.Lib.Pervasives.Rust_mut_binder)
  :named equality_tok_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(157,5-157,25); use=Pulse.Lib.Pervasives.fst(157,5-157,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Pervasives.rust_extraction_attr)
     (or
      (is-Pulse.Lib.Pervasives.Rust_const_fn @x1)
      (is-Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      (is-Pulse.Lib.Pervasives.Rust_derive @x1)
      (is-Pulse.Lib.Pervasives.Rust_mut_binder @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid fuel_guarded_inversion_Pulse.Lib.Pervasives.rust_extraction_attr))
  :named fuel_guarded_inversion_Pulse.Lib.Pervasives.rust_extraction_attr))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_generics_bounds__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
   (Valid (Prims.hasEq U_zero Pulse.Lib.Pervasives.rust_extraction_attr)))
  :named haseqTm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.rust_extraction_attr (Tm_type U_zero))
  :named kinding_Pulse.Lib.Pervasives.rust_extraction_attr@tok))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Pervasives.Rust_derive_@_0 (Pulse.Lib.Pervasives.Rust_derive @x0)) @x0)
    :pattern ((Pulse.Lib.Pervasives.Rust_derive @x0))
    :qid projection_inverse_Pulse.Lib.Pervasives.Rust_derive_@_0))
  :named projection_inverse_Pulse.Lib.Pervasives.Rust_derive_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Pervasives.Rust_generics_bounds_@_0 (Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
     @x0)
    :pattern ((Pulse.Lib.Pervasives.Rust_generics_bounds @x0))
    :qid projection_inverse_Pulse.Lib.Pervasives.Rust_generics_bounds_@_0))
  :named projection_inverse_Pulse.Lib.Pervasives.Rust_generics_bounds_@_0))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_generics_bounds__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Pervasives.rust_extraction_attr)
      ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
      (BoxBool_proj_0 (Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
    :qid refinement_interpretation_Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
  :named refinement_interpretation_Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_generics_bounds__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_derive @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Lib.Pervasives.Rust_derive @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_derive @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid subterm_ordering_Pulse.Lib.Pervasives.Rust_derive))
  :named subterm_ordering_Pulse.Lib.Pervasives.Rust_derive))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
      Pulse.Lib.Pervasives.rust_extraction_attr)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Pervasives.Rust_generics_bounds @x1)
       Pulse.Lib.Pervasives.rust_extraction_attr))
    :qid subterm_ordering_Pulse.Lib.Pervasives.Rust_generics_bounds))
  :named subterm_ordering_Pulse.Lib.Pervasives.Rust_generics_bounds))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasType (Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x0) Prims.bool))
    :pattern ((Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x0))
    :qid typing_Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds))
  :named typing_Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.Rust_const_fn@tok Pulse.Lib.Pervasives.rust_extraction_attr)
  :named typing_tok_Pulse.Lib.Pervasives.Rust_const_fn@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Pervasives.rust_extraction_attr; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_const_fn; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_generics_bounds; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_derive; Namespace Pulse.Lib.Pervasives; Name Pulse.Lib.Pervasives.Rust_mut_binder; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Pulse.Lib.Pervasives.Rust_mut_binder@tok Pulse.Lib.Pervasives.rust_extraction_attr)
  :named typing_tok_Pulse.Lib.Pervasives.Rust_mut_binder@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Lib.Pervasives.rust_extraction_attr{Rust_generics_bounds? _}).
;   (* - Could not prove post-condition *) ~(Rust_generics_bounds? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Rust_generics_bounds__item___0’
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
       (HasType @x0 Tm_refine_a1b021c4d06864c1b6b839c56ddb4acf)
       ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
       (not
        ;; def=Pulse.Lib.Pervasives.fst(159,4-159,24); use=Pulse.Lib.Pervasives.fst(159,4-159,24)
        (BoxBool_proj_0 (Pulse.Lib.Pervasives.uu___is_Rust_generics_bounds @x0))))
      label_1)
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Pervasives.__proj__Rust_generics_bounds__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Pervasives.uu___is_Rust_derive (Term) Term)
(declare-fun Tm_refine_0947a76a8cbd97db305257b42eed4af4 () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Pervasives.uu___is_Rust_derive; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Pervasives.uu___is_Rust_derive @x0)
     (BoxBool (is-Pulse.Lib.Pervasives.Rust_derive @x0)))
    :pattern ((Pulse.Lib.Pervasives.uu___is_Rust_derive @x0))
    :qid disc_equation_Pulse.Lib.Pervasives.Rust_derive))
  :named disc_equation_Pulse.Lib.Pervasives.Rust_derive))
; haseq for Tm_refine_0947a76a8cbd97db305257b42eed4af4
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_derive__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0947a76a8cbd97db305257b42eed4af4))
   (Valid (Prims.hasEq U_zero Pulse.Lib.Pervasives.rust_extraction_attr)))
  :named haseqTm_refine_0947a76a8cbd97db305257b42eed4af4))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_derive__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0947a76a8cbd97db305257b42eed4af4)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Pervasives.rust_extraction_attr)
      ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
      (BoxBool_proj_0 (Pulse.Lib.Pervasives.uu___is_Rust_derive @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0947a76a8cbd97db305257b42eed4af4))
    :qid refinement_interpretation_Tm_refine_0947a76a8cbd97db305257b42eed4af4))
  :named refinement_interpretation_Tm_refine_0947a76a8cbd97db305257b42eed4af4))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Pervasives.__proj__Rust_derive__item___0; Namespace Pulse.Lib.Pervasives
(assert
 (! (HasType Tm_refine_0947a76a8cbd97db305257b42eed4af4 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0947a76a8cbd97db305257b42eed4af4))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Pervasives.uu___is_Rust_derive; Namespace Pulse.Lib.Pervasives
(assert
 (! ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Pervasives.rust_extraction_attr)
     (HasType (Pulse.Lib.Pervasives.uu___is_Rust_derive @x0) Prims.bool))
    :pattern ((Pulse.Lib.Pervasives.uu___is_Rust_derive @x0))
    :qid typing_Pulse.Lib.Pervasives.uu___is_Rust_derive))
  :named typing_Pulse.Lib.Pervasives.uu___is_Rust_derive))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Lib.Pervasives.rust_extraction_attr{Rust_derive? _}).
;   (* - Could not prove post-condition *) ~(Rust_derive? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Rust_derive__item___0’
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
       (HasType @x0 Tm_refine_0947a76a8cbd97db305257b42eed4af4)
       ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
       (not
        ;; def=Pulse.Lib.Pervasives.fst(160,4-160,15); use=Pulse.Lib.Pervasives.fst(160,4-160,15)
        (BoxBool_proj_0 (Pulse.Lib.Pervasives.uu___is_Rust_derive @x0))))
      label_1)
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Pervasives.__proj__Rust_derive__item___0, 1)
; STATUS: unsat
