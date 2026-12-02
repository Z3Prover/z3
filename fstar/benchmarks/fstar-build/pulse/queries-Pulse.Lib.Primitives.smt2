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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
  :named refinement_kinding_Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= (Prims.op_Equality (FStar.UInt32.t Dummy_value) @x2 @x3) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
  :named refinement_interpretation_Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
; haseq for Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x0 @x1))))
    :qid haseqTm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
  :named haseqTm_refine_d4b6e0c056137c5d79faef5cc0a88d11))
; Encoding query formula : forall (r: Pulse.Lib.Reference.ref FStar.UInt32.t)
;   (u4744: FStar.UInt32.t)
;   (v: FStar.UInt32.t)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (u': FStar.UInt32.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p u' i))
;   (_if_hyp: Prims.squash (u4744 = u' == true))
;   (__: Prims.unit).
;   i == u4744
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(43,4-43,70): check_assert
; @Pulse.Lib.Primitives.fst(43,4-43,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(42,4-44,8): check_bind
; @Pulse.Lib.Primitives.fst(42,4-44,8): Tm_Bind
; @Pulse.Lib.Primitives.fst(42,4-44,8): check_bind
; @Pulse.Lib.Primitives.fst(42,4-44,8): Tm_Bind
; @Pulse.Lib.Primitives.fst(42,4-44,8): check_assert
; @Pulse.Lib.Primitives.fst(42,4-44,8): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(42,4-44,8): check_if
; @Pulse.Lib.Primitives.fst(40,2-50,3): Tm_If
; @Pulse.Lib.Primitives.fst(38,1-50,3): check_bind
; @Pulse.Lib.Primitives.fst(38,1-50,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(38,1-50,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(38,1-50,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(38,1-50,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.cas_impl] (...)’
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
       (HasType @x0 (Pulse.Lib.Reference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (FStar.UInt32.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x4 (FStar.UInt32.t Dummy_value))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.UInt32.t Dummy_value)
          @x4
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3))))
       (HasType @x6 (Tm_refine_d4b6e0c056137c5d79faef5cc0a88d11 @x1 @x4))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.Primitives.fst(43,48-43,54); use=Pulse.Lib.Primitives.fst(43,41-43,54)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(43,48-43,54); use=Pulse.Lib.Primitives.fst(43,41-43,54)
       (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3) @x1)))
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

; QUERY ID: (Pulse.Lib.Primitives.cas_impl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.Lib.Box.box (Term) Term)
(declare-fun Pulse.Lib.Box.box_to_ref (Term Term) Term)
(declare-fun Pulse.Lib.Reference.is_full_ref (Universe Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(31,4-31,7); use=Pulse.Lib.Box.fsti(31,4-31,7)
  (forall ((@x0 Term))
   (! (= 103 (Term_constr_id (Pulse.Lib.Box.box @x0)))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid constructor_distinct_Pulse.Lib.Box.box))
  :named constructor_distinct_Pulse.Lib.Box.box))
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
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(31,4-31,7); use=Pulse.Lib.Box.fsti(31,4-31,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Box.box @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid typing_Pulse.Lib.Box.box))
  :named typing_Pulse.Lib.Box.box))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Box.box_to_ref; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(93,4-93,14); use=Pulse.Lib.Box.fsti(93,4-93,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Box.box @x0)))
     (HasType (Pulse.Lib.Box.box_to_ref @x0 @x1) (Pulse.Lib.Reference.ref U_zero @x0)))
    :pattern ((Pulse.Lib.Box.box_to_ref @x0 @x1))
    :qid typing_Pulse.Lib.Box.box_to_ref))
  :named typing_Pulse.Lib.Box.box_to_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.is_full_ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(52,4-52,15); use=Pulse.Lib.Reference.fsti(52,4-52,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1)))
     (HasType (Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Reference.is_full_ref))
  :named typing_Pulse.Lib.Reference.is_full_ref))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b64e9e76efdf3b02029877e918dbaf6c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
      (= @x2 (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; haseq for Tm_refine_b64e9e76efdf3b02029877e918dbaf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1))))
    :qid haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (n: FStar.Ghost.erased FStar.UInt32.t)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (x: FStar.UInt32.t)
;   (__: Prims.squash (x == n)).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(63,2-63,21): st
; @Pulse.Lib.Primitives.fst(63,2-63,21): Tm_ST
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.read_atomic_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x5 (FStar.UInt32.t Dummy_value))
       (HasType @x6 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x5 @x1)))
      ;; def=Pulse.Lib.Primitives.fst(56,35-63,21); use=Pulse.Lib.Primitives.fst(63,6-63,21)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(56,35-63,21); use=Pulse.Lib.Primitives.fst(63,6-63,21)
       (Valid
        ;; def=Pulse.Lib.Primitives.fst(56,35-63,21); use=Pulse.Lib.Primitives.fst(63,6-63,21)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0)))))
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

; QUERY ID: (Pulse.Lib.Primitives.read_atomic_box, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b64e9e76efdf3b02029877e918dbaf6c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
      (= @x2 (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; haseq for Tm_refine_b64e9e76efdf3b02029877e918dbaf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1))))
    :qid haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (n: FStar.Ghost.erased FStar.UInt32.t)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (x: FStar.UInt32.t)
;   (__: Prims.squash (x == n))
;   (__: Prims.unit).
;   n == x
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(64,2-64,3): check_return
; @Pulse.Lib.Primitives.fst(64,2-64,3): Tm_Return
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.read_atomic_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x5 (FStar.UInt32.t Dummy_value))
       (HasType @x6 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x5 @x1))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
       (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x1) @x5)))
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

; QUERY ID: (Pulse.Lib.Primitives.read_atomic_box, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b64e9e76efdf3b02029877e918dbaf6c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_kinding_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
      (= @x2 (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named refinement_interpretation_Tm_refine_b64e9e76efdf3b02029877e918dbaf6c))
; haseq for Tm_refine_b64e9e76efdf3b02029877e918dbaf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(57,25-57,26); use=Pulse.Lib.Primitives.fst(57,25-62,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x0 @x1))))
    :qid haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
  :named haseqTm_refine_b64e9e76efdf3b02029877e918dbaf6c))
(declare-fun Tm_refine_83381063533d66b3f1d8f32eed08db47 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
      (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2) @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; haseq for Tm_refine_83381063533d66b3f1d8f32eed08db47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1))))
    :qid haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
  :named haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t) (n: FStar.Ghost.erased FStar.UInt32.t)
;   (p: PulseCore.FractionalPermission.perm) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (x: FStar.UInt32.t) (__: Prims.squash (x == n)) (__: Prims.unit) (__: FStar.UInt32.t)
;   (__: Prims.squash (n == __)).
;   n == __
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(64,2-64,3): check_return
; @Pulse.Lib.Primitives.fst(64,2-64,3): Tm_Return
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(63,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(61,22-64,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): check_bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(61,2-64,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.read_atomic_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x5 (FStar.UInt32.t Dummy_value))
       (HasType @x6 (Tm_refine_b64e9e76efdf3b02029877e918dbaf6c @x5 @x1))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.UInt32.t Dummy_value))
       (HasType @x9 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x1 @x8)))
      ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(59,23-59,29); use=Pulse.Lib.Primitives.fst(59,16-59,29)
       (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x1) @x8)))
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

; QUERY ID: (Pulse.Lib.Primitives.read_atomic_box, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (x: FStar.UInt32.t)
;   (n: FStar.Ghost.erased FStar.UInt32.t)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(73,2-73,21): st
; @Pulse.Lib.Primitives.fst(73,2-73,21): Tm_ST
; @Pulse.Lib.Primitives.fst(73,2-73,21): Tm_Return
; @Pulse.Lib.Primitives.fst(72,2-73,22): check_bind
; @Pulse.Lib.Primitives.fst(72,2-73,22): Tm_Bind
; @Pulse.Lib.Primitives.fst(72,2-73,22): check_bind
; @Pulse.Lib.Primitives.fst(72,2-73,22): Tm_Bind
; @Pulse.Lib.Primitives.fst(71,2-73,22): check_bind
; @Pulse.Lib.Primitives.fst(71,2-73,22): Tm_Bind
; @Pulse.Lib.Primitives.fst(71,2-73,22): check_bind
; @Pulse.Lib.Primitives.fst(71,2-73,22): Tm_Bind
; @Pulse.Lib.Primitives.fst(71,2-73,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.write_atomic_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Primitives.fst(67,36-73,21); use=Pulse.Lib.Primitives.fst(73,6-73,21)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(67,36-73,21); use=Pulse.Lib.Primitives.fst(73,6-73,21)
       (Valid
        ;; def=Pulse.Lib.Primitives.fst(67,36-73,21); use=Pulse.Lib.Primitives.fst(73,6-73,21)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0)))))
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

; QUERY ID: (Pulse.Lib.Primitives.write_atomic_box, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_83381063533d66b3f1d8f32eed08db47 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
      (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2) @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; haseq for Tm_refine_83381063533d66b3f1d8f32eed08db47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1))))
    :qid haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
  :named haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (u2558: FStar.UInt32.t)
;   (v: FStar.UInt32.t)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true))
;   (__: Prims.squash (i == u2558)).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(85,4-85,23): st
; @Pulse.Lib.Primitives.fst(85,4-85,23): Tm_ST
; @Pulse.Lib.Primitives.fst(85,4-87,5): check_bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): check_bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(84,4-84,15): check_assert
; @Pulse.Lib.Primitives.fst(84,4-84,15): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(84,4-84,15): check_if
; @Pulse.Lib.Primitives.fst(83,2-93,3): Tm_If
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.cas_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (FStar.UInt32.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Prims.unit)
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x6 Prims.bool)
       (HasType
        @x7
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x6 (BoxBool true))))
       (HasType @x8 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x3 @x1)))
      ;; def=Pulse.Lib.Primitives.fst(76,27-85,23); use=Pulse.Lib.Primitives.fst(85,8-85,23)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(76,27-85,23); use=Pulse.Lib.Primitives.fst(85,8-85,23)
       (Valid
        ;; def=Pulse.Lib.Primitives.fst(76,27-85,23); use=Pulse.Lib.Primitives.fst(85,8-85,23)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0)))))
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

; QUERY ID: (Pulse.Lib.Primitives.cas_box, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (u3548: FStar.UInt32.t)
;   (v: FStar.UInt32.t)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)))
;   (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b false)).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r)
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(90,4-90,23): st
; @Pulse.Lib.Primitives.fst(90,4-90,23): Tm_ST
; @Pulse.Lib.Primitives.fst(90,4-92,5): check_bind
; @Pulse.Lib.Primitives.fst(90,4-92,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(90,4-92,5): check_bind
; @Pulse.Lib.Primitives.fst(90,4-92,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(89,4-89,15): check_assert
; @Pulse.Lib.Primitives.fst(89,4-89,15): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(84,4-84,15): check_if
; @Pulse.Lib.Primitives.fst(83,2-93,3): Tm_If
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.cas_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (FStar.UInt32.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Prims.unit)
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x6 Prims.bool)
       (HasType
        @x7
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x6 (BoxBool false)))))
      ;; def=Pulse.Lib.Primitives.fst(76,27-90,23); use=Pulse.Lib.Primitives.fst(90,8-90,23)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(76,27-90,23); use=Pulse.Lib.Primitives.fst(90,8-90,23)
       (Valid
        ;; def=Pulse.Lib.Primitives.fst(76,27-90,23); use=Pulse.Lib.Primitives.fst(90,8-90,23)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0)))))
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

; QUERY ID: (Pulse.Lib.Primitives.cas_box, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_83381063533d66b3f1d8f32eed08db47 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_kinding_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
      (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2) @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
  :named refinement_interpretation_Tm_refine_83381063533d66b3f1d8f32eed08db47))
; haseq for Tm_refine_83381063533d66b3f1d8f32eed08db47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Primitives.fst(77,17-82,34); use=Pulse.Lib.Primitives.fst(77,17-84,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x0 @x1))))
    :qid haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
  :named haseqTm_refine_83381063533d66b3f1d8f32eed08db47))
; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t) (u4256: FStar.UInt32.t) (v: FStar.UInt32.t)
;   (i: FStar.Ghost.erased FStar.UInt32.t) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref r))) (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.squash (i == u4256))
;   (__: Prims.unit).
;   i == u4256
; Context: While encoding a query
; @Pulse.Lib.Primitives.fst(86,4-86,64): check_assert
; @Pulse.Lib.Primitives.fst(86,4-86,64): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(85,4-87,5): check_bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): check_bind
; @Pulse.Lib.Primitives.fst(85,4-87,5): Tm_Bind
; @Pulse.Lib.Primitives.fst(84,4-84,15): check_assert
; @Pulse.Lib.Primitives.fst(84,4-84,15): Tm_ProofHintWithBinders
; @Pulse.Lib.Primitives.fst(84,4-84,15): check_if
; @Pulse.Lib.Primitives.fst(83,2-93,3): Tm_If
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): check_tot_bind
; @Pulse.Lib.Primitives.fst(81,22-93,3): Tm_TotBind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): check_bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_Bind
; @Pulse.Lib.Primitives.fst(81,2-93,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Primitives.cas_box] (...)’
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (FStar.UInt32.t Dummy_value))
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Prims.unit)
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.Box.box_to_ref (FStar.UInt32.t Dummy_value) @x0))))
       (HasType @x6 Prims.bool)
       (HasType
        @x7
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x6 (BoxBool true))))
       (HasType @x8 (Tm_refine_83381063533d66b3f1d8f32eed08db47 @x3 @x1))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.Primitives.fst(86,46-86,52); use=Pulse.Lib.Primitives.fst(86,39-86,52)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fst(86,46-86,52); use=Pulse.Lib.Primitives.fst(86,39-86,52)
       (= (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x3) @x1)))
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

; QUERY ID: (Pulse.Lib.Primitives.cas_box, 3)
; STATUS: unsat
