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
; Constructor
(declare-fun PulseCore.KnotInstantiation.Inv (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.None (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.None_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Pred (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.hogs_val_ (Term) Term)
; token
(declare-fun PulseCore.KnotInstantiation.hogs_val_@tok () Term)
(declare-fun PulseCore.KnotInstantiation.uu___is_Inv (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a35e52e8784900ef412153aaae8dda20 (Term) Term)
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
(define-fun is-PulseCore.KnotInstantiation.Inv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Inv
    (PulseCore.KnotInstantiation.Inv_@x __@x0)
    (PulseCore.KnotInstantiation.Inv_@_0 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (= __@x0 (PulseCore.KnotInstantiation.None (PulseCore.KnotInstantiation.None_@x __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Pred ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 121)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Pred
    (PulseCore.KnotInstantiation.Pred_@x __@x0)
    (PulseCore.KnotInstantiation.Pred_@_0 __@x0)))))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 116 (Term_constr_id (PulseCore.KnotInstantiation.Inv @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Inv))
  :named constructor_distinct_PulseCore.KnotInstantiation.Inv))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= 111 (Term_constr_id (PulseCore.KnotInstantiation.None @x0)))
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.None))
  :named constructor_distinct_PulseCore.KnotInstantiation.None))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 121 (Term_constr_id (PulseCore.KnotInstantiation.Pred @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Pred))
  :named constructor_distinct_PulseCore.KnotInstantiation.Pred))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (= 104 (Term_constr_id (PulseCore.KnotInstantiation.hogs_val_ @x0)))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
  :named constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Inv))
  :named data_elim_PulseCore.KnotInstantiation.Inv))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (HasTypeFuel @u0 @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid data_elim_PulseCore.KnotInstantiation.None))
  :named data_elim_PulseCore.KnotInstantiation.None))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Pred))
  :named data_elim_PulseCore.KnotInstantiation.Pred))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.None@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.None@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
; Discriminator equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_Inv; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.uu___is_Inv @x0 @x1)
     (BoxBool (is-PulseCore.KnotInstantiation.Inv @x1)))
    :pattern ((PulseCore.KnotInstantiation.uu___is_Inv @x0 @x1))
    :qid disc_equation_PulseCore.KnotInstantiation.Inv))
  :named disc_equation_PulseCore.KnotInstantiation.Inv))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 105 (Term_constr_id PulseCore.KnotInstantiation.hogs_val_@tok))
  :named fresh_token_PulseCore.KnotInstantiation.hogs_val_@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (or
      (and
       (is-PulseCore.KnotInstantiation.None @x1)
       (= @x2 (PulseCore.KnotInstantiation.None_@x @x1)))
      (and (is-PulseCore.KnotInstantiation.Inv @x1) (= @x2 (PulseCore.KnotInstantiation.Inv_@x @x1)))
      (and
       (is-PulseCore.KnotInstantiation.Pred @x1)
       (= @x2 (PulseCore.KnotInstantiation.Pred_@x @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a35e52e8784900ef412153aaae8dda20
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Inv__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x0)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (PulseCore.KnotInstantiation.hogs_val_ @x0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x0))))
    :qid haseqTm_refine_a35e52e8784900ef412153aaae8dda20))
  :named haseqTm_refine_a35e52e8784900ef412153aaae8dda20))
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (and
   (IsTotFun PulseCore.KnotInstantiation.hogs_val_@tok)
   ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType
       (PulseCore.KnotInstantiation.hogs_val_ @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
     :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
     :qid kinding_PulseCore.KnotInstantiation.hogs_val_@tok)))
  :named kinding_PulseCore.KnotInstantiation.hogs_val_@tok))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@_0 (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@x (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.KnotInstantiation.None_@x (PulseCore.KnotInstantiation.None @x0)) @x0)
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid projection_inverse_PulseCore.KnotInstantiation.None_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.None_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@_0 (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@x (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Inv__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
      (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Inv @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x2)))
    :qid refinement_interpretation_Tm_refine_a35e52e8784900ef412153aaae8dda20))
  :named refinement_interpretation_Tm_refine_a35e52e8784900ef412153aaae8dda20))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Inv__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_a35e52e8784900ef412153aaae8dda20))
  :named refinement_kinding_Tm_refine_a35e52e8784900ef412153aaae8dda20))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Inv @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Inv))
  :named subterm_ordering_PulseCore.KnotInstantiation.Inv))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Pred @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Pred))
  :named subterm_ordering_PulseCore.KnotInstantiation.Pred))
; name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0)
     (PulseCore.KnotInstantiation.hogs_val_ @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
  :named token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_Inv; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType (PulseCore.KnotInstantiation.uu___is_Inv @x0 @x1) Prims.bool))
    :pattern ((PulseCore.KnotInstantiation.uu___is_Inv @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.uu___is_Inv))
  :named typing_PulseCore.KnotInstantiation.uu___is_Inv))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: Type) (projectee: _: PulseCore.KnotInstantiation.hogs_val_ x {Inv? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(Inv? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Inv__item___0’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (Tm_refine_a35e52e8784900ef412153aaae8dda20 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.bool)
          ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
          (not
           ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
           (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Inv @x0 @x1))))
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

; QUERY ID: (PulseCore.KnotInstantiation.__proj__Inv__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.uu___is_Pred (Term Term) Term)
(declare-fun Tm_refine_dc29bca2da0ab51a24c9a406f7934907 (Term) Term)
; Discriminator equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.uu___is_Pred @x0 @x1)
     (BoxBool (is-PulseCore.KnotInstantiation.Pred @x1)))
    :pattern ((PulseCore.KnotInstantiation.uu___is_Pred @x0 @x1))
    :qid disc_equation_PulseCore.KnotInstantiation.Pred))
  :named disc_equation_PulseCore.KnotInstantiation.Pred))
; haseq for Tm_refine_dc29bca2da0ab51a24c9a406f7934907
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Pred__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x0)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (PulseCore.KnotInstantiation.hogs_val_ @x0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x0))))
    :qid haseqTm_refine_dc29bca2da0ab51a24c9a406f7934907))
  :named haseqTm_refine_dc29bca2da0ab51a24c9a406f7934907))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Pred__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
      (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Pred @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x2)))
    :qid refinement_interpretation_Tm_refine_dc29bca2da0ab51a24c9a406f7934907))
  :named refinement_interpretation_Tm_refine_dc29bca2da0ab51a24c9a406f7934907))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Pred__item___0; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_dc29bca2da0ab51a24c9a406f7934907))
  :named refinement_kinding_Tm_refine_dc29bca2da0ab51a24c9a406f7934907))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType (PulseCore.KnotInstantiation.uu___is_Pred @x0 @x1) Prims.bool))
    :pattern ((PulseCore.KnotInstantiation.uu___is_Pred @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.uu___is_Pred))
  :named typing_PulseCore.KnotInstantiation.uu___is_Pred))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: Type) (projectee: _: PulseCore.KnotInstantiation.hogs_val_ x {Pred? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(Pred? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pred__item___0’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (Tm_refine_dc29bca2da0ab51a24c9a406f7934907 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.bool)
          ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
          (not
           ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
           (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Pred @x0 @x1))))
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

; QUERY ID: (PulseCore.KnotInstantiation.__proj__Pred__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.uu___is_None (Term Term) Term)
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_None; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.uu___is_None @x0 @x1)
     (BoxBool (is-PulseCore.KnotInstantiation.None @x1)))
    :pattern ((PulseCore.KnotInstantiation.uu___is_None @x0 @x1))
    :qid disc_equation_PulseCore.KnotInstantiation.None))
  :named disc_equation_PulseCore.KnotInstantiation.None))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_None; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType (PulseCore.KnotInstantiation.uu___is_None @x0 @x1) Prims.bool))
    :pattern ((PulseCore.KnotInstantiation.uu___is_None @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.uu___is_None))
  :named typing_PulseCore.KnotInstantiation.uu___is_None))
(push) ;; push{1
(declare-fun label_1 () Bool)
; _: x -> y
(declare-fun Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d (Term Term) Term)
; kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x2 @x3)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x2))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; Encoding query formula : forall (x: Type) (y: Type) (f: (_: x -> y)) (v: PulseCore.KnotInstantiation.hogs_val_ x).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool) (k: Prims.pure_post (PulseCore.KnotInstantiation.hogs_val_ y)).
;     (forall (x: PulseCore.KnotInstantiation.hogs_val_ y). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(None? v) /\ ~(Pred? v) /\ ~(Inv? v) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_hogs_val’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x2 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1))
       (HasType @x3 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fsti(39,2-42,22)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.bool)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (Prims.pure_post
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (PulseCore.KnotInstantiation.hogs_val_ @x1)))
             ;; def=Prims.fst(368,29-368,90); use=PulseCore.KnotInstantiation.fsti(39,2-42,22)
             (forall ((@x6 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.KnotInstantiation.fsti(39,2-42,22)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=PulseCore.KnotInstantiation.fsti(39,2-42,22)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.3))
             ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
             (not
              ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
              (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_None @x0 @x3)))
             ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
             (not
              ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
              (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Pred @x0 @x3)))
             ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
             (not
              ;; def=PulseCore.KnotInstantiation.fsti(38,34-38,35); use=PulseCore.KnotInstantiation.fsti(39,8-39,9)
              (BoxBool_proj_0 (PulseCore.KnotInstantiation.uu___is_Inv @x0 @x3))))
            label_1)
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

; QUERY ID: (PulseCore.KnotInstantiation.map_hogs_val, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b (Term Universe Universe Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
; interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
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
; interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2))
     (and
      ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2)))
    :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq))
  :named defn_equation_FStar.FunctionalExtensionality.feq))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq.1)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq))
  :named equation_FStar.FunctionalExtensionality.feq))
; Equation for FStar.FunctionalExtensionality.is_restricted
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted))
  :named equation_FStar.FunctionalExtensionality.is_restricted))
; Equation for FStar.FunctionalExtensionality.restricted_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_t))
  :named equation_FStar.FunctionalExtensionality.restricted_t))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_a94de11175d00fdbbdf07b37c09f231c
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
; interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 (ApplyTT @x4 @x0) (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
; kinding_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
  :named l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
; Lemma: FStar.FunctionalExtensionality.extensionality
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fsti(133,21-133,72)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
       (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fsti(133,41-133,71)
      (=
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality))
  :named lemma_FStar.FunctionalExtensionality.extensionality))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
      (FStar.FunctionalExtensionality.feq
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fsti(84,12-84,58)
     (=
      (FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
; refinement_interpretation
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
       (FStar.FunctionalExtensionality.is_restricted @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq))
  :named typing_FStar.FunctionalExtensionality.feq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted))
  :named typing_FStar.FunctionalExtensionality.is_restricted))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(74,4-74,13); use=FStar.FunctionalExtensionality.fsti(74,4-74,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain))
  :named typing_FStar.FunctionalExtensionality.on_domain))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_t))
  :named typing_FStar.FunctionalExtensionality.restricted_t))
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
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,11-264,19); use=Prims.fst(264,11-264,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Forall @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Forall @u0 @x1 @x2))
    :qid typing_Prims.l_Forall))
  :named typing_Prims.l_Forall))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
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
(declare-fun uu___215 () Universe)
; universe local constant
(declare-fun uu___216 () Universe)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fsti(44,50-44,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named refinement_kinding_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fsti(44,50-44,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fsti(44,50-44,62)
      (= (ApplyTT @x3 @x4) (ApplyTT @x5 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named refinement_interpretation_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; haseq for Tm_refine_34fef43756ab57e6ad8f1f5355159dd0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fsti(44,50-44,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named haseqTm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; x: t -> squash (f x == g x)
(declare-fun Tm_arrow_6430c358b45af4936355046c0fa37915 (Term Universe Term Term Universe) Term)
; kinding_Tm_arrow_6430c358b45af4936355046c0fa37915
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,11-44,62); use=PulseCore.KnotInstantiation.fsti(44,38-44,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4))
    :pattern
     ((HasType (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4)))
    :qid kinding_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named kinding_Tm_arrow_6430c358b45af4936355046c0fa37915))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,11-44,62); use=PulseCore.KnotInstantiation.fsti(44,38-44,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x2 @u3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x2 @u3 @x4 @x5 @u6)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_6430c358b45af4936355046c0fa37915))
; interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,11-44,62); use=PulseCore.KnotInstantiation.fsti(44,38-44,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(44,11-44,62); use=PulseCore.KnotInstantiation.fsti(44,38-44,62)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x6 @x4)))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x1 @u2 @x3 @x4 @u5)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915))
(declare-fun Tm_refine_e72a6ff6d53a395a6494040d27bfb239 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named refinement_kinding_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=PulseCore.KnotInstantiation.fsti(45,22-45,32); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
         (= (ApplyTT @x5 @x7) (ApplyTT @x6 @x7)))
        :qid refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
; haseq for Tm_refine_e72a6ff6d53a395a6494040d27bfb239
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named haseqTm_refine_e72a6ff6d53a395a6494040d27bfb239))







; Encoding query formula : forall (t: Type)
;   (s: Type)
;   (f: FStar.FunctionalExtensionality.restricted_t t (fun _ -> s))
;   (g: FStar.FunctionalExtensionality.restricted_t t (fun _ -> s))
;   (h: (x: t -> Prims.squash (f x == g x))).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (forall (x: t). f x == g x))
;     (any_result: Prims.squash (forall (x: t). f x == g x))
;     (pure_result: Prims.unit).
;     (FStar.FunctionalExtensionality.feq f g <==>
;       FStar.FunctionalExtensionality.on_domain t f == FStar.FunctionalExtensionality.on_domain t g) ==>
;     f == g
; Context: While encoding a query
; While typechecking the top-level declaration ‘let f_ext’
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
       (HasType @x0 (Tm_type uu___215))
       (HasType @x1 (Tm_type uu___216))
       (HasType
        @x2
        (FStar.FunctionalExtensionality.restricted_t
         uu___215
         uu___216
         @x0
         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 uu___216 uu___215 @x1)))
       (HasType
        @x3
        (FStar.FunctionalExtensionality.restricted_t
         uu___215
         uu___216
         @x0
         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 uu___216 uu___215 @x1)))
       (HasType @x4 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 uu___216 @x2 @x3 uu___215)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 uu___215 uu___216 @x0 @x2 @x3))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fsti(45,2-46,26)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 uu___215 uu___216 @x0 @x2 @x3))
            ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fsti(46,4-46,18)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=PulseCore.KnotInstantiation.fsti(46,4-46,18)
                (iff
                 ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=PulseCore.KnotInstantiation.fsti(46,4-46,18)
                 (Valid
                  ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=PulseCore.KnotInstantiation.fsti(46,4-46,18)
                  (FStar.FunctionalExtensionality.feq
                   uu___215
                   uu___216
                   @x0
                   (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 uu___216 uu___215 @x1)
                   @x2
                   @x3))
                 ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=PulseCore.KnotInstantiation.fsti(46,4-46,18)
                 (=
                  (FStar.FunctionalExtensionality.on_domain
                   uu___215
                   uu___216
                   @x0
                   (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 uu___216 uu___215 @x1)
                   @x2)
                  (FStar.FunctionalExtensionality.on_domain
                   uu___215
                   uu___216
                   @x0
                   (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 uu___216 uu___215 @x1)
                   @x3))))
               ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fsti(46,2-46,26)
               (or
                label_1
                ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fsti(46,2-46,26)
                (= @x2 @x3)))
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

; QUERY ID: (PulseCore.KnotInstantiation.f_ext, 1)
; STATUS: unsat
