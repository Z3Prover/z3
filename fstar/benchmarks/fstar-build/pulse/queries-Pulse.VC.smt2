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
(set-option :smt.arith.nl false)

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
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Pulse.Typing.Env.env () Term)
; Constructor
(declare-fun Pulse.VC.Equiv (Term Term Term) Term)
; Projector
(declare-fun Pulse.VC.Equiv_@_0 (Term) Term)
; Projector
(declare-fun Pulse.VC.Equiv_@_1 (Term) Term)
; Projector
(declare-fun Pulse.VC.Equiv_@_2 (Term) Term)
; Constructor
(declare-fun Pulse.VC.Trivial () Term)
; data constructor proxy: Pulse.VC.Trivial
(declare-fun Pulse.VC.Trivial@tok () Term)
; Constructor
(declare-fun Pulse.VC.WellTypedGhost (Term Term Term) Term)
; Projector
(declare-fun Pulse.VC.WellTypedGhost_@_0 (Term) Term)
; Projector
(declare-fun Pulse.VC.WellTypedGhost_@_1 (Term) Term)
; Projector
(declare-fun Pulse.VC.WellTypedGhost_@_2 (Term) Term)
(declare-fun Pulse.VC.uu___is_Equiv (Term) Term)
; Constructor
(declare-fun Pulse.VC.vc_t () Term)
(declare-fun Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
(define-fun is-Pulse.VC.Equiv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (Pulse.VC.Equiv (Pulse.VC.Equiv_@_0 __@x0) (Pulse.VC.Equiv_@_1 __@x0) (Pulse.VC.Equiv_@_2 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.VC.Trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 110) (= __@x0 Pulse.VC.Trivial)))
; Discriminator definition
(define-fun is-Pulse.VC.WellTypedGhost ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 117)
  (=
   __@x0
   (Pulse.VC.WellTypedGhost
    (Pulse.VC.WellTypedGhost_@_0 __@x0)
    (Pulse.VC.WellTypedGhost_@_1 __@x0)
    (Pulse.VC.WellTypedGhost_@_2 __@x0)))))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 112 (Term_constr_id (Pulse.VC.Equiv @x0 @x1 @x2)))
    :pattern ((Pulse.VC.Equiv @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.VC.Equiv))
  :named constructor_distinct_Pulse.VC.Equiv))
; Constructor distinct
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! (= 110 (Term_constr_id Pulse.VC.Trivial)) :named constructor_distinct_Pulse.VC.Trivial))
; Constructor distinct
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 117 (Term_constr_id (Pulse.VC.WellTypedGhost @x0 @x1 @x2)))
    :pattern ((Pulse.VC.WellTypedGhost @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.VC.WellTypedGhost))
  :named constructor_distinct_Pulse.VC.WellTypedGhost))
; Constructor distinct
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! (= 104 (Term_constr_id Pulse.VC.vc_t)) :named constructor_distinct_Pulse.VC.vc_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term)))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid data_elim_Pulse.VC.Equiv))
  :named data_elim_Pulse.VC.Equiv))
; data constructor typing elim
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid data_elim_Pulse.VC.WellTypedGhost))
  :named data_elim_Pulse.VC.WellTypedGhost))
; data constructor typing intro
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel @u0 (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t))
    :pattern ((HasTypeFuel @u0 (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid data_typing_intro_Pulse.VC.Equiv@tok))
  :named data_typing_intro_Pulse.VC.Equiv@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(15,4-15,11); use=Pulse.VC.fsti(15,4-15,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.VC.Trivial Pulse.VC.vc_t)
    :pattern ((HasTypeFuel @u0 Pulse.VC.Trivial Pulse.VC.vc_t))
    :qid data_typing_intro_Pulse.VC.Trivial@tok))
  :named data_typing_intro_Pulse.VC.Trivial@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ))
     (HasTypeFuel @u0 (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t))
    :pattern ((HasTypeFuel @u0 (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid data_typing_intro_Pulse.VC.WellTypedGhost@tok))
  :named data_typing_intro_Pulse.VC.WellTypedGhost@tok))
; Discriminator equation
;;; Fact-ids: Name Pulse.VC.uu___is_Equiv; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term))
   (! (= (Pulse.VC.uu___is_Equiv @x0) (BoxBool (is-Pulse.VC.Equiv @x0)))
    :pattern ((Pulse.VC.uu___is_Equiv @x0))
    :qid disc_equation_Pulse.VC.Equiv))
  :named disc_equation_Pulse.VC.Equiv))
; equality for proxy
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! (= Pulse.VC.Trivial@tok Pulse.VC.Trivial) :named equality_tok_Pulse.VC.Trivial@tok))
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; inversion axiom
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(14,5-14,9); use=Pulse.VC.fsti(14,5-14,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.VC.vc_t)
     (or (is-Pulse.VC.Trivial @x1) (is-Pulse.VC.Equiv @x1) (is-Pulse.VC.WellTypedGhost @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.VC.vc_t))
    :qid fuel_guarded_inversion_Pulse.VC.vc_t))
  :named fuel_guarded_inversion_Pulse.VC.vc_t))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero))
  :named function_token_typing_Pulse.Typing.Env.env))
; haseq for Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3
;;; Fact-ids: Name Pulse.VC.__proj__Equiv__item___0; Namespace Pulse.VC
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
   (Valid (Prims.hasEq U_zero Pulse.VC.vc_t)))
  :named haseqTm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! (HasType Pulse.VC.vc_t (Tm_type U_zero)) :named kinding_Pulse.VC.vc_t@tok))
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
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.Equiv_@_0 (Pulse.VC.Equiv @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.VC.Equiv @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.Equiv_@_0))
  :named projection_inverse_Pulse.VC.Equiv_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.Equiv_@_1 (Pulse.VC.Equiv @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.VC.Equiv @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.Equiv_@_1))
  :named projection_inverse_Pulse.VC.Equiv_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.Equiv_@_2 (Pulse.VC.Equiv @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.VC.Equiv @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.Equiv_@_2))
  :named projection_inverse_Pulse.VC.Equiv_@_2))
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.WellTypedGhost_@_0 (Pulse.VC.WellTypedGhost @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.VC.WellTypedGhost @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.WellTypedGhost_@_0))
  :named projection_inverse_Pulse.VC.WellTypedGhost_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.WellTypedGhost_@_1 (Pulse.VC.WellTypedGhost @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.VC.WellTypedGhost @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.WellTypedGhost_@_1))
  :named projection_inverse_Pulse.VC.WellTypedGhost_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.VC.WellTypedGhost_@_2 (Pulse.VC.WellTypedGhost @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.VC.WellTypedGhost @x0 @x1 @x2))
    :qid projection_inverse_Pulse.VC.WellTypedGhost_@_2))
  :named projection_inverse_Pulse.VC.WellTypedGhost_@_2))
; refinement_interpretation
;;; Fact-ids: Name Pulse.VC.__proj__Equiv__item___0; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3)
     (and
      (HasTypeFuel @u0 @x1 Pulse.VC.vc_t)
      ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
      (BoxBool_proj_0 (Pulse.VC.uu___is_Equiv @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
    :qid refinement_interpretation_Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
  :named refinement_interpretation_Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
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
; refinement kinding
;;; Fact-ids: Name Pulse.VC.__proj__Equiv__item___0; Namespace Pulse.VC
(assert
 (! (HasType Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t)
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.VC.Equiv @x1 @x2 @x3)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.VC.Equiv @x1 @x2 @x3)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Pulse.VC.Equiv @x1 @x2 @x3)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.VC.Equiv @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid subterm_ordering_Pulse.VC.Equiv))
  :named subterm_ordering_Pulse.VC.Equiv))
; subterm ordering
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.VC.WellTypedGhost @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.VC.WellTypedGhost @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.VC.WellTypedGhost @x1 @x2 @x3)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.VC.WellTypedGhost @x1 @x2 @x3) Pulse.VC.vc_t))
    :qid subterm_ordering_Pulse.VC.WellTypedGhost))
  :named subterm_ordering_Pulse.VC.WellTypedGhost))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero)) :named typing_Pulse.Typing.Env.env))
; free var typing
;;; Fact-ids: Name Pulse.VC.uu___is_Equiv; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.VC.vc_t) (HasType (Pulse.VC.uu___is_Equiv @x0) Prims.bool))
    :pattern ((Pulse.VC.uu___is_Equiv @x0))
    :qid typing_Pulse.VC.uu___is_Equiv))
  :named typing_Pulse.VC.uu___is_Equiv))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.VC.vc_t; Namespace Pulse.VC; Name Pulse.VC.Trivial; Namespace Pulse.VC; Name Pulse.VC.Equiv; Namespace Pulse.VC; Name Pulse.VC.WellTypedGhost; Namespace Pulse.VC
(assert
 (! (HasType Pulse.VC.Trivial@tok Pulse.VC.vc_t) :named typing_tok_Pulse.VC.Trivial@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{Equiv? _}).
;   (* - Could not prove post-condition *) ~(Equiv? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Equiv__item___0’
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
       (HasType @x0 Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3)
       ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
       (not
        ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
        (BoxBool_proj_0 (Pulse.VC.uu___is_Equiv @x0))))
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

; QUERY ID: (Pulse.VC.__proj__Equiv__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{Equiv? _}).
;   (* - Could not prove post-condition *) ~(Equiv? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Equiv__item___1’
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
       (HasType @x0 Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3)
       ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
       (not
        ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
        (BoxBool_proj_0 (Pulse.VC.uu___is_Equiv @x0))))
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

; QUERY ID: (Pulse.VC.__proj__Equiv__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{Equiv? _}).
;   (* - Could not prove post-condition *) ~(Equiv? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Equiv__item___2’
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
       (HasType @x0 Tm_refine_0a49a229ce6720c9d537666f6b1e2ee3)
       ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
       (not
        ;; def=Pulse.VC.fsti(16,4-16,9); use=Pulse.VC.fsti(16,4-16,9)
        (BoxBool_proj_0 (Pulse.VC.uu___is_Equiv @x0))))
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

; QUERY ID: (Pulse.VC.__proj__Equiv__item___2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.VC.uu___is_WellTypedGhost (Term) Term)
(declare-fun Tm_refine_f64457103af0f0fc0ee410fc7db41468 () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.VC.uu___is_WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term))
   (! (= (Pulse.VC.uu___is_WellTypedGhost @x0) (BoxBool (is-Pulse.VC.WellTypedGhost @x0)))
    :pattern ((Pulse.VC.uu___is_WellTypedGhost @x0))
    :qid disc_equation_Pulse.VC.WellTypedGhost))
  :named disc_equation_Pulse.VC.WellTypedGhost))
; haseq for Tm_refine_f64457103af0f0fc0ee410fc7db41468
;;; Fact-ids: Name Pulse.VC.__proj__WellTypedGhost__item___0; Namespace Pulse.VC
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f64457103af0f0fc0ee410fc7db41468))
   (Valid (Prims.hasEq U_zero Pulse.VC.vc_t)))
  :named haseqTm_refine_f64457103af0f0fc0ee410fc7db41468))
; refinement_interpretation
;;; Fact-ids: Name Pulse.VC.__proj__WellTypedGhost__item___0; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f64457103af0f0fc0ee410fc7db41468)
     (and
      (HasTypeFuel @u0 @x1 Pulse.VC.vc_t)
      ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
      (BoxBool_proj_0 (Pulse.VC.uu___is_WellTypedGhost @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f64457103af0f0fc0ee410fc7db41468))
    :qid refinement_interpretation_Tm_refine_f64457103af0f0fc0ee410fc7db41468))
  :named refinement_interpretation_Tm_refine_f64457103af0f0fc0ee410fc7db41468))
; refinement kinding
;;; Fact-ids: Name Pulse.VC.__proj__WellTypedGhost__item___0; Namespace Pulse.VC
(assert
 (! (HasType Tm_refine_f64457103af0f0fc0ee410fc7db41468 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f64457103af0f0fc0ee410fc7db41468))
; free var typing
;;; Fact-ids: Name Pulse.VC.uu___is_WellTypedGhost; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.VC.vc_t)
     (HasType (Pulse.VC.uu___is_WellTypedGhost @x0) Prims.bool))
    :pattern ((Pulse.VC.uu___is_WellTypedGhost @x0))
    :qid typing_Pulse.VC.uu___is_WellTypedGhost))
  :named typing_Pulse.VC.uu___is_WellTypedGhost))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{WellTypedGhost? _}).
;   (* - Could not prove post-condition *) ~(WellTypedGhost? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WellTypedGhost__item___0’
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
       (HasType @x0 Tm_refine_f64457103af0f0fc0ee410fc7db41468)
       ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
       (not
        ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
        (BoxBool_proj_0 (Pulse.VC.uu___is_WellTypedGhost @x0))))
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

; QUERY ID: (Pulse.VC.__proj__WellTypedGhost__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{WellTypedGhost? _}).
;   (* - Could not prove post-condition *) ~(WellTypedGhost? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WellTypedGhost__item___1’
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
       (HasType @x0 Tm_refine_f64457103af0f0fc0ee410fc7db41468)
       ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
       (not
        ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
        (BoxBool_proj_0 (Pulse.VC.uu___is_WellTypedGhost @x0))))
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

; QUERY ID: (Pulse.VC.__proj__WellTypedGhost__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.VC.vc_t{WellTypedGhost? _}).
;   (* - Could not prove post-condition *) ~(WellTypedGhost? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WellTypedGhost__item___2’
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
       (HasType @x0 Tm_refine_f64457103af0f0fc0ee410fc7db41468)
       ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
       (not
        ;; def=Pulse.VC.fsti(17,4-17,18); use=Pulse.VC.fsti(17,4-17,18)
        (BoxBool_proj_0 (Pulse.VC.uu___is_WellTypedGhost @x0))))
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

; QUERY ID: (Pulse.VC.__proj__WellTypedGhost__item___2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.VC.uu___is_Trivial (Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Pulse.VC.uu___is_Trivial; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(15,4-15,11); use=Pulse.VC.fsti(15,4-15,11)
  (forall ((@x0 Term))
   (! (= (Pulse.VC.uu___is_Trivial @x0) (BoxBool (is-Pulse.VC.Trivial @x0)))
    :pattern ((Pulse.VC.uu___is_Trivial @x0))
    :qid disc_equation_Pulse.VC.Trivial))
  :named disc_equation_Pulse.VC.Trivial))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
; free var typing
;;; Fact-ids: Name Pulse.VC.uu___is_Trivial; Namespace Pulse.VC
(assert
 (! ;; def=Pulse.VC.fsti(15,4-15,11); use=Pulse.VC.fsti(15,4-15,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.VC.vc_t) (HasType (Pulse.VC.uu___is_Trivial @x0) Prims.bool))
    :pattern ((Pulse.VC.uu___is_Trivial @x0))
    :qid typing_Pulse.VC.uu___is_Trivial))
  :named typing_Pulse.VC.uu___is_Trivial))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (vc: Pulse.VC.vc_t).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Type0).
;     (forall (x: Type0). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Trivial? vc) /\ ~(Equiv? vc) /\ ~(WellTypedGhost? vc) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let discharged’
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
      (HasType @x0 Pulse.VC.vc_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post (U_succ U_zero) (Tm_type U_zero)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.VC.fsti(21,2-26,53)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.VC.fsti(21,2-26,53)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.VC.fsti(21,2-26,53)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
          (not
           ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
           (BoxBool_proj_0 (Pulse.VC.uu___is_Trivial @x0)))
          ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
          (not
           ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
           (BoxBool_proj_0 (Pulse.VC.uu___is_Equiv @x0)))
          ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
          (not
           ;; def=Pulse.VC.fsti(20,16-20,18); use=Pulse.VC.fsti(21,8-21,10)
           (BoxBool_proj_0 (Pulse.VC.uu___is_WellTypedGhost @x0))))
         label_1)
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

; QUERY ID: (Pulse.VC.discharged, 1)
; STATUS: unsat
